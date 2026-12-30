"""Cost script: two-server cube PIR with product subset-XOR tables (CGKS d = 3 messages + four-Russians tile
tables) at exact concrete costs (rules.md revision 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the closed-form expressions of the cost
theorem in proof.md (section 0) (ct_point, cube_GQ, cube_GR, Dec, DecTop), lists the native points, and contains a
small-case test (small_case_test) that builds the preprocessing, answer, query and reconstruction circuits gate by
gate at small parameters, checks their sizes and the layout against the closed forms, checks every stored entry,
resolves every read from its address, simulates the whole protocol, and runs a single-gate replacement scan
({0, 1, a, NOT a, b, NOT b}) on every built circuit.

Parameters: cm in {1, 9}; e1, e2, e3 >= 2; N1 = cm 2^e1, N2 = 2^e2, N3 = 2^e3, each a multiple of w = 32768;
tile widths ga, gb >= 1. For k = 0, 1, 2 let (a_k, b_k) be the other two coordinates (a_k < b_k),
P_k = chunks(N_{a_k}, ga), Q_k = chunks(N_{b_k}, gb); require |P_k| >= 3, |Q_k| >= 3, |P_k| or |Q_k| even.
T_k = |P_k| |Q_k|, E_k = (sum_A 2^|A|)(sum_B 2^|B|), F_k = (sum_A (2^|A| - 1))(sum_B (2^|B| - 1)),
sigma(Q) = sum_B (2^|B| - 1 - |B|), m = N1 + N2 + N3, n0 = N1 N2 N3.
    per server (both identical):
      S = sum_k N_k E_k,  R = B = sum_k T_k N_k / w,  U = w R,  Cq = Ca = m,
      GA = sum_k N_k (T_k - 1),
      GP = sum_k N_k F_k + N1 N2 sigma(chunks(N3, gb)) + N1 N3 sigma(chunks(N2, gb))
    client:
      GQ = DecTop(cm, e1) + Dec(e2) + Dec(e3) + m,   DecTop(1, e) = Dec(e),  DecTop(9, e) = Dec(e) + 13 + 9 2^e
      GR = 3 m - 1
    where Dec(0) = Dec(1) = 0, Dec(k) = 2^k + Dec(ceil(k/2)) + Dec(floor(k/2)) for k >= 2.
    errors: perfect correctness, perfect privacy.
"""

W = 32768

# ----------------------------------------------------------------------------- gate-level builder
# Any function of at most two input bits costs 1; wires, fan-out and constants are free; constants are folded,
# f(x, x) and f(x, NOT x) are folded, and identical gates are merged (same rules as the challenge's reference
# builder). A NOT of a wire is recorded as a "not" node; the closed forms below never contain a standalone NOT
# feeding a counted gate (negations are absorbed into the consuming gate's truth table, see gate()).
ZERO, ONE = -1, -2


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y). A "not" node given as an input is absorbed into the
        table (the gate reads the un-negated wire), so negations never cost a separate gate when consumed."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        # absorb negated inputs into the truth table
        if a >= 0 and self.nodes[a][0] == "not":
            a = self.nodes[a][1]
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
            return self.gate(table, a, b)
        if b >= 0 and self.nodes[b][0] == "not":
            b = self.nodes[b][1]
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
            return self.gate(table, a, b)
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); wv = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); wv = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return wv if (g0, g1) == (0, 1) else self.NOT(wv)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)

    def size(self, outputs):
        """Number of gates (2-input gates and NOT nodes) that feed an output."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")


def _slice(table, x, y, mask):
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs, mask):
    """Evaluate the circuit on many inputs at once; columns[i] is the bit-sliced value of input wire i.
    Returns the bit-sliced values of the requested wires (outputs may be negated "not" nodes)."""
    val = {ZERO: 0, ONE: mask}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column & mask
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]], val[node[3]], mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] for o in outputs]


def single_gate_scan(c, columns, outputs, mask):
    """Single-gate replacement scan over the executions given bit-sliced in `columns`: for every gate feeding an
    output, try replacing it by 0, 1, a, NOT a, b, NOT b (a, b its inputs; for a NOT node: 0, 1, its input) and
    report every gate for which all outputs are unchanged on all given executions. Returns the list (empty if
    no gate is removable)."""
    nodes = c.nodes
    base = {ZERO: 0, ONE: mask}
    for wire, col in zip(c.inputs, columns):
        base[wire] = col & mask
    order = []
    for i, nd in enumerate(nodes):
        if nd[0] == "g":
            base[i] = _slice(nd[1], base[nd[2]], base[nd[3]], mask)
            order.append(i)
        elif nd[0] == "not":
            base[i] = ~base[nd[1]] & mask
            order.append(i)
    seen, stack = set(), [o for o in outputs if o >= 0]
    while stack:
        u = stack.pop()
        if u < 0 or u in seen:
            continue
        seen.add(u)
        nd = nodes[u]
        if nd[0] == "g":
            stack += [nd[2], nd[3]]
        elif nd[0] == "not":
            stack.append(nd[1])
    want = [base[o] if o >= 0 else (0 if o == ZERO else mask) for o in outputs]
    outset = {}
    for pos, o in enumerate(outputs):
        if o >= 0:
            outset.setdefault(o, []).append(pos)
    fanout = {}
    for i in order:
        nd = nodes[i]
        for u in ([nd[2], nd[3]] if nd[0] == "g" else [nd[1]]):
            if u >= 0:
                fanout.setdefault(u, []).append(i)
    import heapq
    removable = []
    for g in order:
        if g not in seen:
            continue
        nd = nodes[g]
        ins = [nd[2], nd[3]] if nd[0] == "g" else [nd[1]]
        cands = [0, mask]
        for u in ins:
            cands += [base[u], ~base[u] & mask] if nd[0] == "g" else [base[u]]
        for repl in cands:
            # event-driven re-evaluation of the fan-out cone of g: nodes are evaluated when popped, in increasing
            # index order (a topological order), so all their inputs are final by then
            changed = {g: repl}
            differs = False
            if repl != base[g]:
                if g in outset:
                    differs = True
                heap = list(fanout.get(g, ()))
                heapq.heapify(heap)
                queued = set(heap)
                while heap and not differs:
                    f = heapq.heappop(heap)
                    ndf = nodes[f]
                    if ndf[0] == "g":
                        nv = _slice(ndf[1], changed.get(ndf[2], base.get(ndf[2])), changed.get(ndf[3], base.get(ndf[3])), mask)
                    else:
                        nv = ~changed.get(ndf[1], base.get(ndf[1])) & mask
                    if nv == base[f]:
                        continue
                    changed[f] = nv
                    if f in outset:
                        differs = True
                        break
                    for f2 in fanout.get(f, ()):
                        if f2 not in queued:
                            queued.add(f2)
                            heapq.heappush(heap, f2)
            if not differs:
                removable.append((g, nd))
                break
    return removable


# ----------------------------------------------------------------------------- shared sub-circuits
def Dec(k):
    """Gates of the full binary decoder of k bits built by build_decoder (all 2^k lines)."""
    if k <= 1:
        return 0
    return 2 ** k + Dec((k + 1) // 2) + Dec(k // 2)


def build_decoder(c, bits):
    """Full decoder: returns the 2^k lines [value(bits) = v], v = 0 .. 2^k - 1 (bits LSB first).
    k = 0: the single line is the constant 1. k = 1: the lines are the literals NOT b0, b0 (no gate).
    k >= 2: split into the low ceil(k/2) bits and the high floor(k/2) bits, decode both halves recursively, and
    AND every (low line, high line) pair: line v = lowline[v mod 2^h] AND highline[v >> h], h = ceil(k/2)."""
    k = len(bits)
    if k == 0:
        return [ONE]
    if k == 1:
        return [c.NOT(bits[0]), bits[0]]
    h = (k + 1) // 2
    lo = build_decoder(c, bits[:h])
    hi = build_decoder(c, bits[h:])
    return [c.AND(lo[v & ((1 << h) - 1)], hi[v >> h]) for v in range(1 << k)]


# ----------------------------------------------------------------------------- the cube scheme
CM_ALLOWED = (1, 9)


def index_bits(cm, e1, e2, e3):
    """ceil(log2 n0) for n0 = cm 2^(e1+e2+e3): e1 + e2 + e3 (cm = 1) or e1 + e2 + e3 + 4 (cm = 9, 8 < 9 < 16)."""
    return e1 + e2 + e3 + (0 if cm == 1 else 4)


def build_dec9(c, b):
    """Decoder of a 4-bit value v = b0 + 2 b1 + 4 b2 + 8 b3 known to lie in [0, 9): returns the 9 lines [v = j].
    On this domain b3 = 1 only for v = 8, and v mod 8 = j (1 <= j <= 7) only for v = j. So
      line j (1 <= j <= 7) = 3-bit decoder line j of (b0, b1, b2)           (build_decoder, Dec(3) = 12 gates)
      line 0 = (3-bit decoder line 0) AND NOT b3                            (1 gate)
      line 8 = b3                                                           (wire, no gate)
    13 gates in all."""
    d3 = build_decoder(c, b[:3])
    return [c.AND(d3[0], c.NOT(b[3]))] + d3[1:] + [b[3]]


def build_top_decoder(c, cm, bits):
    """Lines [i1 = j], j in [N1], N1 = cm 2^e1, from the bits of i1 (LSB first; e1 bits for cm = 1, e1 + 4 bits for
    cm = 9). cm = 1: build_decoder. cm = 9 (e1 >= 2): line j = lo[j mod 2^e1] AND hi[j >> e1] where lo is the full
    decoder of the low e1 bits and hi = build_dec9 of the top 4 bits (i1 < 9 2^e1 means the top 4 bits lie in
    [0, 9)); Dec(e1) + 13 + 9 2^e1 gates."""
    if cm == 1:
        return build_decoder(c, bits)
    e1 = len(bits) - 4
    lo = build_decoder(c, bits[:e1])
    hi = build_dec9(c, bits[e1:])
    return [c.AND(lo[j & ((1 << e1) - 1)], hi[j >> e1]) for j in range(9 << e1)]


def DecTop(cm, e1):
    """Gates of build_top_decoder."""
    return Dec(e1) if cm == 1 else Dec(e1) + 13 + 9 * 2 ** e1


def cube_GQ(cm, e1, e2, e3):
    return DecTop(cm, e1) + Dec(e2) + Dec(e3) + cm * 2 ** e1 + 2 ** e2 + 2 ** e3


def cube_GR(cm, e1, e2, e3):
    return 3 * (cm * 2 ** e1 + 2 ** e2 + 2 ** e3) - 1


def cube_build_query(cm, e1, e2, e3):
    """Query circuit. Inputs: the index bits (LSB first: i3 = bits 0..e3-1, i2 = next e2, i1 = top e1), then the
    coins T1, T2, T3. Outputs q1 = (T1, T2, T3) (wires) and q2 = (T1 XOR dec1, T2 XOR dec2, T3 XOR dec3), where
    dec_k is the decoder of i_k (build_top_decoder for k = 1, build_decoder for k = 2, 3)."""
    N = [cm * 2 ** e1, 2 ** e2, 2 ** e3]
    c = Circuit()
    idx = [c.input() for _ in range(index_bits(cm, e1, e2, e3))]
    T = [[c.input() for _ in range(Nk)] for Nk in N]
    ibits = [idx[e3 + e2:], idx[e3:e3 + e2], idx[:e3]]
    dec = [build_top_decoder(c, cm, ibits[0]), build_decoder(c, ibits[1]), build_decoder(c, ibits[2])]
    q1 = [t_ for Tk in T for t_ in Tk]
    q2 = [c.XOR(T[k][j], dec[k][j]) for k in range(3) for j in range(N[k])]
    state = [d_ for dk in dec for d_ in dk]
    return c, idx, T, q1, q2, state


def cube_build_reconstruct(cm, e1, e2, e3):
    """Reconstruction circuit. Inputs: the client's state (the decoder lines dec_k), then server 1's answer (z1, z2, z3), then server 2's
    (z1', z2', z3'). For each k: v_k[j] = z_k[j] XOR z_k'[j] (N_k XORs), s_k = XOR_j (dec_k[j] AND v_k[j])
    (N_k ANDs, N_k - 1 XORs, using the decoder lines of the query circuit, which are part of the client's state
    and are not recounted); output s_1 XOR s_2 XOR s_3 (2 XORs).
    The decoder lines are fed as inputs here (they are wires of the query circuit, counted in GQ)."""
    N = [cm * 2 ** e1, 2 ** e2, 2 ** e3]
    c = Circuit()
    dec = [[c.input() for _ in range(Nk)] for Nk in N]
    Z1 = [[c.input() for _ in range(Nk)] for Nk in N]
    Z2 = [[c.input() for _ in range(Nk)] for Nk in N]
    s = []
    for k in range(3):
        v = [c.XOR(a, b) for a, b in zip(Z1[k], Z2[k])]
        terms = [c.AND(dec[k][j], v[j]) for j in range(N[k])]
        acc = terms[0]
        for t_ in terms[1:]:
            acc = c.XOR(acc, t_)
        s.append(acc)
    out = c.XOR(c.XOR(s[0], s[1]), s[2])
    return c, dec, Z1, Z2, out
# ----------------------------------------------------------------------------- product subset-XOR tables (CT)
# Coordinates are numbered 0, 1, 2 for (j1, j2, j3). Table k serves the answer family z_k: its rows are the values
# r of coordinate k, and it tiles the other two coordinates (a, b) = TABLE_PAIR[k] (a < b) into chunks.
TABLE_PAIR = {0: (1, 2), 1: (0, 2), 2: (0, 1)}


def ct_chunks(N, g):
    """Split [N] into consecutive chunks of size g, the last one possibly shorter: list of (start, size)."""
    out, s = [], 0
    while s < N:
        out.append((s, min(g, N - s)))
        s += g
    return out


def ct_sides(cm, e1, e2, e3):
    return [cm * 2 ** e1, 2 ** e2, 2 ** e3]


def ct_table(cm, e1, e2, e3, ga, gb, k):
    """Layout of table k: chunk lists, tiles (row-major in (chunk of a, chunk of b)), the offset cell of every tile
    (as (a value, b value)), the offset of every tile's entries inside a row block, and the entry count E_k."""
    N = ct_sides(cm, e1, e2, e3)
    a, b = TABLE_PAIR[k]
    Pa, Pb = ct_chunks(N[a], ga), ct_chunks(N[b], gb)
    na, nb = len(Pa), len(Pb)
    if na < 3 or nb < 3 or (na % 2 and nb % 2):
        raise ValueError("table %d needs >= 3 chunks on both sides and an even count on one side" % k)
    pair_a = (na % 2 == 0)
    tiles, off = [], 0
    for iA in range(na):
        for iB in range(nb):
            if pair_a:     # partner (iA ^ 1, iB); shared offset cell in chunk 2*(iA//2)+2 of a and chunk iB+1 of b
                oa, ob = Pa[(2 * (iA // 2) + 2) % na][0], Pb[(iB + 1) % nb][0]
            else:          # partner (iA, iB ^ 1); shared offset cell in chunk iA+1 of a and chunk 2*(iB//2)+2 of b
                oa, ob = Pa[(iA + 1) % na][0], Pb[(2 * (iB // 2) + 2) % nb][0]
            (sa, la), (sb, lb) = Pa[iA], Pb[iB]
            tiles.append(dict(sa=sa, la=la, sb=sb, lb=lb, ca=oa, cb=ob, off=off))
            off += 2 ** (la + lb)
    return dict(k=k, a=a, b=b, rows=N[k], Pa=Pa, Pb=Pb, tiles=tiles, E=off, pair_a=pair_a)


def ct_cell(cm, e1, e2, e3, coords):
    """Bit position of the cell with coordinates (j1, j2, j3)."""
    N = ct_sides(cm, e1, e2, e3)
    return coords[2] + N[2] * (coords[1] + N[1] * coords[0])


def _coords(k, a, b, r, va, vb):
    c3 = [0, 0, 0]
    c3[k], c3[a], c3[b] = r, va, vb
    return c3


def ct_chunk_sizes(N, g):
    """Multiset of chunk sizes of ct_chunks(N, g) as {size: count}, without listing the chunks."""
    d = {g: N // g} if N // g else {}
    if N % g:
        d[N % g] = d.get(N % g, 0) + 1
    return d


def ct_point(cm, e1, e2, e3, ga, gb, w=W):
    """Closed forms of proof.md section 0 (CT family), evaluated from the chunk-size multisets."""
    if cm not in CM_ALLOWED or min(e1, e2, e3) < 2 or 2 ** (e1 + e2 + e3) % w:
        raise ValueError("bad parameters")
    N = ct_sides(cm, e1, e2, e3)
    if any(Nk % w for Nk in N):
        raise ValueError("every side must be a multiple of w")
    n0 = N[0] * N[1] * N[2]
    tot = lambda d, f: sum(cnt * f(l) for l, cnt in d.items())
    S = R = GA = GP = 0
    for k in range(3):
        a, b = TABLE_PAIR[k]
        Pa, Pb = ct_chunk_sizes(N[a], ga), ct_chunk_sizes(N[b], gb)
        na, nb = sum(Pa.values()), sum(Pb.values())
        if na < 3 or nb < 3 or (na % 2 and nb % 2):
            raise ValueError("table %d needs >= 3 chunks on both sides and an even count on one side" % k)
        T = na * nb
        S += N[k] * tot(Pa, lambda l: 2 ** l) * tot(Pb, lambda l: 2 ** l)
        R += T * (N[k] // w)
        GA += N[k] * (T - 1)
        GP += N[k] * tot(Pa, lambda l: 2 ** l - 1) * tot(Pb, lambda l: 2 ** l - 1)
    sig = lambda d: tot(d, lambda l: 2 ** l - 1 - l)
    GP += N[0] * N[1] * sig(ct_chunk_sizes(N[2], gb)) + N[0] * N[2] * sig(ct_chunk_sizes(N[1], gb))
    m = sum(N)
    server = dict(S=S, R=R, B=R, U=R * w, GA=GA, GP=GP, Cq=m, Ca=m)
    return dict(family="cube-product-tables", params=dict(cm=cm, e1=e1, e2=e2, e3=e3, ga=ga, gb=gb), n0=n0,
                servers=[dict(server), dict(server)], GQ=cube_GQ(cm, e1, e2, e3), GR=cube_GR(cm, e1, e2, e3),
                kc="perfect", kp="perfect")


def ct_build_preprocess(cm, e1, e2, e3, ga, gb, w):
    """Preprocessing circuit: inputs the n0 database bits; outputs the stored string DS in position order.
    DS = table 0 | table 1 | table 2; table k = for each row block beta (rows beta*w .. beta*w + w - 1), for each tile
    t, for each u in [2^(la + lb)], the w entries E_t[u][r] of that row block, where u = ua + 2^la * ub and
      E_t[u][r] = x[offset cell of t in row r] XOR XOR_{alpha in ua, beta' in ub} x[row r, a = sa + alpha, b = sb + beta'].
    Gates: R(row, a value, chunk of b, ub) = XOR_{beta' in ub} x[...] for |ub| >= 2 (one gate per subset, shared by
    tables 0 and 1, which both chunk coordinate 2 by gb), and E[ua][ub] = E[ua - low(ua)][ub] XOR R(.., sa + low(ua),
    .., ub) for ua, ub non-empty (one gate each), with E[empty][ub] = E[ua][empty] = the offset bit (a wire)."""
    N = ct_sides(cm, e1, e2, e3)
    c = Circuit()
    x = [c.input() for _ in range(N[0] * N[1] * N[2])]
    Rc = {}

    def Rsum(k, a, b, r, va, sb, ub):
        key = (tuple(sorted(((k, r), (a, va)))), b, sb, ub)
        if key in Rc:
            return Rc[key]
        bits = [j for j in range(ub.bit_length()) if (ub >> j) & 1]
        if len(bits) == 1:
            v = x[ct_cell(cm, e1, e2, e3, _coords(k, a, b, r, va, sb + bits[0]))]
        else:
            hb = bits[-1]
            v = c.XOR(Rsum(k, a, b, r, va, sb, ub ^ (1 << hb)), x[ct_cell(cm, e1, e2, e3, _coords(k, a, b, r, va, sb + hb))])
        Rc[key] = v
        return v
    out = []
    for k in range(3):
        tb = ct_table(cm, e1, e2, e3, ga, gb, k)
        a, b = tb["a"], tb["b"]
        ent = {}
        for r in range(N[k]):
            for ti, t in enumerate(tb["tiles"]):
                cbit = x[ct_cell(cm, e1, e2, e3, _coords(k, a, b, r, t["ca"], t["cb"]))]
                E = {}
                for ub in range(2 ** t["lb"]):
                    for ua in range(2 ** t["la"]):
                        if ua == 0 or ub == 0:
                            E[ua, ub] = cbit
                        else:
                            low = (ua & -ua).bit_length() - 1
                            E[ua, ub] = c.XOR(E[ua ^ (1 << low), ub], Rsum(k, a, b, r, t["sa"] + low, t["sb"], ub))
                for u in range(2 ** (t["la"] + t["lb"])):
                    ent[r, ti, u] = E[u & ((1 << t["la"]) - 1), u >> t["la"]]
        for beta in range(N[k] // w):
            for ti, t in enumerate(tb["tiles"]):
                for u in range(2 ** (t["la"] + t["lb"])):
                    out += [ent[r, ti, u] for r in range(beta * w, beta * w + w)]
    return c, x, out


def ct_build_answer(cm, e1, e2, e3, ga, gb, w):
    """Answer circuit (both servers). Inputs: the query (T1, T2, T3) as m wires, then the w output wires of every read
    node. Read node (k, beta, t) has address base_k + beta * E_k + off_t (constant) plus the offset u_t, the binary
    number whose bits (LSB first) are the query bits U_a[sa .. sa + la - 1] followed by U_b[sb .. sb + lb - 1] (no
    gate). Output z_k[r] = XOR over the tiles t of table k (in order) of bit r - beta*w of read node (k, beta, t),
    beta = r // w: T_k - 1 gates per row."""
    N = ct_sides(cm, e1, e2, e3)
    c = Circuit()
    q = [c.input() for _ in range(sum(N))]
    qoff = [0, N[0], N[0] + N[1]]
    reads, base, z = [], 0, []
    for k in range(3):
        tb = ct_table(cm, e1, e2, e3, ga, gb, k)
        a, b = tb["a"], tb["b"]
        rd = {}
        for beta in range(N[k] // w):
            for ti, t in enumerate(tb["tiles"]):
                offw = [q[qoff[a] + t["sa"] + j] for j in range(t["la"])] + [q[qoff[b] + t["sb"] + j] for j in range(t["lb"])]
                outs = [c.input() for _ in range(w)]
                reads.append(dict(base=base + beta * tb["E"] + t["off"], offset=offw, outs=outs))
                rd[beta, ti] = outs
        for r in range(N[k]):
            terms = [rd[r // w, ti][r % w] for ti in range(len(tb["tiles"]))]
            acc = terms[0]
            for t_ in terms[1:]:
                acc = c.XOR(acc, t_)
            z.append(acc)
        base += (N[k] // w) * tb["E"]
    return c, q, reads, z, base


CT_SMALL = [(9, 2, 3, 3, 2, 2), (9, 2, 3, 3, 2, 3), (9, 2, 3, 3, 3, 2), (1, 3, 3, 3, 3, 2), (9, 2, 3, 4, 3, 3),
            (9, 2, 4, 3, 3, 3)]


def _sliced_z(cm, e1, e2, e3, dcols, TT):
    """z1, z2, z3 for every database at once (bit d of each value = database d), from the definition."""
    N = ct_sides(cm, e1, e2, e3)
    T1, T2, T3 = TT
    z = [[0] * N[0], [0] * N[1], [0] * N[2]]
    for j1 in range(N[0]):
        for j2 in range(N[1]):
            for j3 in range(N[2]):
                v = dcols[ct_cell(cm, e1, e2, e3, (j1, j2, j3))]
                if T2[j2] and T3[j3]:
                    z[0][j1] ^= v
                if T1[j1] and T3[j3]:
                    z[1][j2] ^= v
                if T1[j1] and T2[j2]:
                    z[2][j3] ^= v
    return z[0] + z[1] + z[2]


def _resolve_reads(reads, qword_of, qw0, DSsel, w_test, nexec):
    """Bit-sliced read outputs: for every read node, its address on execution e is base + the value of its offset
    wires (query bits of execution e); DSsel(e, position) gives the stored bit. Asserts 0 <= address < blocks."""
    cols = {}
    for rdn in reads:
        addrs = []
        for e in range(nexec):
            T = qword_of(e)
            addrs.append(rdn["base"] + sum(((T >> (wv - qw0)) & 1) << j for j, wv in enumerate(rdn["offset"])))
        for bit, wv in enumerate(rdn["outs"]):
            cols[wv] = _col([DSsel(e, addrs[e] * w_test + bit) for e in range(nexec)])
        rdn["_addrs"] = addrs
    return cols


def ct_small_test(cases=CT_SMALL, w_test=4):
    """For each case (proof.md section 6):
    (1) build the preprocessing circuit at word size w_test, check S and G_P against ct_point, evaluate it on 12
        databases (8 pseudo-random, all-ones, 3 unit) and check every stored entry against its definition; scan it (on 40 databases);
    (2) build the answer circuit, check R, the block count and G_A, evaluate it with every read resolved from its
        address (constant base + offset wires, checked to lie in [0, S/w)) on 64 queries for all 12 databases, and
        compare z with the definition; scan it;
    (3) run the whole protocol (query circuit, answer circuits of both servers over the stored string,
        reconstruction circuit) on 256 indices (including 0 and n0 - 1), 2 coin strings and 2 databases."""
    checked = 0
    h = 0x2545F4914F6CDD1D
    for (cm, e1, e2, e3, ga, gb) in cases:
        N = ct_sides(cm, e1, e2, e3)
        n0, m = N[0] * N[1] * N[2], sum(N)
        pt = ct_point(cm, e1, e2, e3, ga, gb, w=w_test)
        sv = pt["servers"][0]
        dbs = []
        for _ in range(8):
            xx = []
            for _ in range(n0):
                h = _lcg(h)
                xx.append((h >> 33) & 1)
            dbs.append(xx)
        dbs.append([1] * n0)
        for e in (0, n0 // 2 + 1, n0 - 1):
            xx = [0] * n0
            xx[e] = 1
            dbs.append(xx)
        D = len(dbs)
        dmask = (1 << D) - 1
        # ---- (1) preprocessing
        cp, xw, dsw = ct_build_preprocess(cm, e1, e2, e3, ga, gb, w_test)
        assert len(dsw) == sv["S"], ("S", len(dsw), sv["S"])
        assert cp.size(dsw) == sv["GP"], ("GP", cp.size(dsw), sv["GP"])
        dcols = [_col([xx[p] for xx in dbs]) for p in range(n0)]
        dsv = evaluate_sliced(cp, dcols, dsw, dmask)
        base = 0
        for k in range(3):
            tb = ct_table(cm, e1, e2, e3, ga, gb, k)
            a, b = tb["a"], tb["b"]
            for r in range(N[k]):
                for t in tb["tiles"]:
                    for u in range(2 ** (t["la"] + t["lb"])):
                        ua, ub = u & ((1 << t["la"]) - 1), u >> t["la"]
                        v = dcols[ct_cell(cm, e1, e2, e3, _coords(k, a, b, r, t["ca"], t["cb"]))]
                        for al in range(t["la"]):
                            for be in range(t["lb"]):
                                if (ua >> al) & 1 and (ub >> be) & 1:
                                    v ^= dcols[ct_cell(cm, e1, e2, e3, _coords(k, a, b, r, t["sa"] + al, t["sb"] + be))]
                        pos = (base + (r // w_test) * tb["E"] + t["off"] + u) * w_test + r % w_test
                        assert dsv[pos] == v, ("entry", k, r, u)
            base += (N[k] // w_test) * tb["E"]
        # the scan uses 28 further pseudo-random databases besides the 12 (with few databases, two different
        # functions can coincide on all of them by chance, which would make the scan report a false positive)
        extra = []
        for _ in range(28 * n0):
            h = _lcg(h)
            extra.append((h >> 37) & 1)
        scols = [dcols[p] | (_col(extra[p::n0]) << D) for p in range(n0)]
        assert single_gate_scan(cp, scols, dsw, (1 << (D + 28)) - 1) == [], ("GP scan", cm, e1, e2, e3, ga, gb)
        # ---- (2) answer circuit; execution e = qi * D + d
        ca, qw, reads, zw, nblocks = ct_build_answer(cm, e1, e2, e3, ga, gb, w_test)
        assert nblocks == base and nblocks * w_test == sv["S"] and len(reads) == sv["R"], ("layout", nblocks)
        assert ca.size(zw) == sv["GA"], ("GA", ca.size(zw), sv["GA"])
        qs = coin_strings(m, exhaustive=False, count=64)
        nex = len(qs) * D
        emask = (1 << nex) - 1
        colmap = {wv: _col([(qs[e // D] >> j) & 1 for e in range(nex)]) for j, wv in enumerate(qw)}
        colmap.update(_resolve_reads(reads, lambda e: qs[e // D], qw[0],
                                     lambda e, p: (dsv[p] >> (e % D)) & 1, w_test, nex))
        for rdn in reads:
            assert all(0 <= ad < nblocks for ad in rdn["_addrs"])
        cols = [colmap[i] for i in ca.inputs]
        zv = evaluate_sliced(ca, cols, zw, emask)
        for qi, T in enumerate(qs):
            TT = [[(T >> (o + j)) & 1 for j in range(N[kk])] for kk, o in enumerate((0, N[0], N[0] + N[1]))]
            want = _sliced_z(cm, e1, e2, e3, dcols, TT)
            assert [(v >> (qi * D)) & dmask for v in zv] == want, ("answer", cm, e1, e2, e3, ga, gb, T)
        assert single_gate_scan(ca, cols, zw, emask) == [], ("GA scan", cm, e1, e2, e3, ga, gb)
        checked += nex
        # ---- (3) whole protocol, bit-sliced over executions (index, coin string, database)
        cq, idx, Tq_w, q1, q2, state = cube_build_query(cm, e1, e2, e3)
        cr, decw, Z1w, Z2w, out = cube_build_reconstruct(cm, e1, e2, e3)
        coins = coin_strings(m, exhaustive=False, count=2)
        idset, hh = {0, n0 - 1}, 977
        while len(idset) < min(256, n0):
            hh = _lcg(hh)
            idset.add((hh >> 23) % n0)
        idxs = sorted(idset)
        ex = [(i, T, d) for i in idxs for T in coins for d in (0, D - 1)]
        nx = len(ex)
        xm = (1 << nx) - 1
        cw = [t_ for Tk in Tq_w for t_ in Tk]
        qin = {wv: _col([(i >> j) & 1 for (i, T, d) in ex]) for j, wv in enumerate(idx)}
        qin.update({wv: _col([(T >> j) & 1 for (i, T, d) in ex]) for j, wv in enumerate(cw)})
        qv = evaluate_sliced(cq, [qin[v] for v in cq.inputs], q1 + q2 + state, xm)
        ans = []
        for qq in (qv[:m], qv[m:2 * m]):
            words = [sum(((qq[j] >> e) & 1) << j for j in range(m)) for e in range(nx)]
            cm_ = {wv: qq[j] for j, wv in enumerate(qw)}
            cm_.update(_resolve_reads(reads, lambda e: words[e], qw[0],
                                      lambda e, p: (dsv[p] >> ex[e][2]) & 1, w_test, nx))
            ans.append(evaluate_sliced(ca, [cm_[v] for v in ca.inputs], zw, xm))
        got = evaluate_sliced(cr, qv[2 * m:] + ans[0] + ans[1], [out], xm)[0]
        assert got == _col([dbs[d][i] for (i, T, d) in ex]), ("end-to-end", cm, e1, e2, e3, ga, gb)
        checked += nx
    return checked


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
def _lcg(h):
    return (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)


def _direct_z(cm, e1, e2, e3, x, T):
    """Direct computation of (z1, z2, z3) from the definitions (no circuit)."""
    N1, N2, N3 = cm * 2 ** e1, 2 ** e2, 2 ** e3
    T1, T2, T3 = T
    z1 = [0] * N1; z2 = [0] * N2; z3 = [0] * N3
    for j1 in range(N1):
        for j2 in range(N2):
            for j3 in range(N3):
                b = x[ct_cell(cm, e1, e2, e3, (j1, j2, j3))]
                if b:
                    if T2[j2] and T3[j3]:
                        z1[j1] ^= 1
                    if T1[j1] and T3[j3]:
                        z2[j2] ^= 1
                    if T1[j1] and T2[j2]:
                        z3[j3] ^= 1
    return z1, z2, z3


SMALL_CASES = [(1, 2, 2, 2), (1, 2, 2, 3), (1, 2, 3, 2), (1, 3, 2, 2), (9, 2, 2, 2)]


def _col(bits):
    """Bit-sliced column: bit e of the result is bits[e]."""
    return int("".join("1" if b else "0" for b in reversed(bits)), 2) if bits else 0


def coin_strings(m, exhaustive, count):
    """All 2^m coin strings, or a deterministic sample of `count` of them (always including all-zeros and
    all-ones)."""
    if exhaustive:
        return list(range(2 ** m))
    out, h = {0, 2 ** m - 1}, 0x5851F42D4C957F2D ^ m
    while len(out) < count:
        h = _lcg(h)
        out.add((h >> 11) % (2 ** m))
    return sorted(out)


def client_small_test(cases=SMALL_CASES):
    """Client circuits, for every case (proof.md section 6):
    (2) build the query circuit, check GQ, check q1, q2 and the state lines on every index and every coin string
        (exhaustive when m <= 12, otherwise 128 strings including all-zeros and all-ones), check (m <= 12) that
        q2 runs over all 2^m strings exactly once for every index, and scan it;
    (3) build the reconstruction circuit, check GR, and run the whole protocol on every index, a sample of the
        coin strings of (2) and the 9 databases (queries from the query circuit, answers from _direct_z, the
        definition, which ct_small_test shows the answer circuits compute), asserting that the reconstruction circuit outputs x_i; scan it."""
    checked = 0
    h = 0x9E3779B97F4A7C15
    for cm, e1, e2, e3 in cases:
        N = [cm * 2 ** e1, 2 ** e2, 2 ** e3]
        n0 = N[0] * N[1] * N[2]
        m = sum(N)
        pt = dict(GQ=cube_GQ(cm, e1, e2, e3), GR=cube_GR(cm, e1, e2, e3))
        # databases: pseudo-random, all ones, and a few unit databases
        dbs = []
        for _ in range(5):
            xx = []
            for _ in range(n0):
                h = _lcg(h)
                xx.append((h >> 31) & 1)
            dbs.append(xx)
        dbs.append([1] * n0)
        for e in (0, n0 // 3, n0 - 1):
            dbs.append([1 if q == e else 0 for q in range(n0)])
        # ---- (2) query circuit, every index and every coin string (bit-sliced; column bit e = execution e)
        cq, idx, Tq_w, q1, q2, state = cube_build_query(cm, e1, e2, e3)
        assert cq.size(q1 + q2 + state) == pt["GQ"], ("GQ", cm, e1, e2, e3, cq.size(q1 + q2 + state))
        Tq = coin_strings(m, exhaustive=(m <= 12), count=128)
        qexecs = [(i, T) for i in range(n0) for T in Tq]
        QE = len(qexecs)
        qmask = (1 << QE) - 1
        col = lambda f: _col([f(i, T) for (i, T) in qexecs])
        qcols = [col(lambda i, T, b=b: (i >> b) & 1) for b in range(len(idx))]
        coin_cols = [col(lambda i, T, b=b: (T >> b) & 1) for b in range(m)]
        coords = lambda i: (i // (N[2] * N[1]), (i // N[2]) % N[1], i % N[2])
        onehot_cols = [col(lambda i, T, k=k, j=j: 1 if coords(i)[k] == j else 0) for k in range(3) for j in range(N[k])]
        qv = evaluate_sliced(cq, qcols + coin_cols, q1 + q2 + state, qmask)
        assert qv[:m] == coin_cols, ("q1", cm, e1, e2, e3)
        assert qv[m:2 * m] == [a ^ b for a, b in zip(coin_cols, onehot_cols)], ("q2", cm, e1, e2, e3)
        assert qv[2 * m:] == onehot_cols, ("state", cm, e1, e2, e3)
        assert single_gate_scan(cq, qcols + coin_cols, q1 + q2 + state, qmask) == [], ("GQ scan", cm, e1, e2, e3)
        checked += QE
        q2val = {}
        for e, (i, T) in enumerate(qexecs):
            q2val[i, T] = [(qv[m + q] >> e) & 1 for q in range(m)] if (m <= 12 or T in Tq[:: max(1, len(Tq) * n0 // 1536)]) else None
        # ---- (4) privacy: q2 = q1 XOR onehot(i) was checked above on every execution, so for each index q2 is a
        # fixed shift of the uniform coin string; when the coin strings are exhaustive, also check directly that
        # the circuit's q2 runs over all 2^m strings exactly once for every index
        if m <= 12:
            for i in range(n0):
                assert len({tuple(q2val[i, T]) for T in Tq}) == 2 ** m, ("privacy", cm, e1, e2, e3, i)
        # ---- (3) reconstruction and the whole protocol
        cr, decw, Z1w, Z2w, out = cube_build_reconstruct(cm, e1, e2, e3)
        assert cr.size([out]) == pt["GR"], ("GR", cm, e1, e2, e3)
        rexecs = []
        coin_sample = Tq[:: max(1, len(Tq) * n0 // 1536)]  # 24 strings at n0 = 64, 3 at n0 = 576
        for xx in dbs:
            for i in range(n0):
                for T in coin_sample:
                    Tl = [(T >> b) & 1 for b in range(m)]
                    sp = lambda L: (L[:N[0]], L[N[0]:N[0] + N[1]], L[N[0] + N[1]:])
                    a1 = _direct_z(cm, e1, e2, e3, xx, sp(Tl))
                    a2 = _direct_z(cm, e1, e2, e3, xx, sp(q2val[i, T]))
                    i3, i2, i1 = i % N[2], (i // N[2]) % N[1], i // (N[2] * N[1])
                    onehot = [1 if j == i1 else 0 for j in range(N[0])] + [1 if j == i2 else 0 for j in range(N[1])] + \
                             [1 if j == i3 else 0 for j in range(N[2])]
                    rexecs.append((onehot, a1[0] + a1[1] + a1[2], a2[0] + a2[1] + a2[2], xx[i]))
        RE = len(rexecs)
        rmask = (1 << RE) - 1
        rcols = [_col([r[0][q] for r in rexecs]) for q in range(m)]
        rcols += [_col([r[1][q] for r in rexecs]) for q in range(m)]
        rcols += [_col([r[2][q] for r in rexecs]) for q in range(m)]
        got = evaluate_sliced(cr, rcols, [out], rmask)[0]
        assert got == _col([r[3] for r in rexecs]), ("end-to-end", cm, e1, e2, e3)
        assert single_gate_scan(cr, rcols, [out], rmask) == [], ("GR scan", cm, e1, e2, e3)
        checked += RE
    return checked


def small_case_test():
    return client_small_test() + ct_small_test()


# ----------------------------------------------------------------------------- native points
PARAMS = [(9, 15, 17, 18, ga, gb) for ga, gb in ((2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (6, 6), (6, 7))]


def _pid(cm, e1, e2, e3, ga, gb):
    return f"ct{cm}x{e1}_{e2}_{e3}_g{ga}{gb}"


def native_points(w=W):
    return [dict(ct_point(*p, w=w), id=_pid(*p)) for p in PARAMS]


def nominations(k=16):
    """No direct sum is nominated: every native point is used with the pad conversion."""
    return []


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["id"], "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"],
                  "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]), "P=%d" % (s["S"] + s["GP"]))
        print(nominations())
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "executions_checked": checked,
                           "client_cases": SMALL_CASES, "table_cases": CT_SMALL}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({
                "id": p["id"],
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p", "kp": "p",
            })
        noms = [{k2: str(v) for k2, v in nm.items()} for nm in nominations(k)]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": noms}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
