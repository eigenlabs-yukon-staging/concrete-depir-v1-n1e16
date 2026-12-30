"""Cost script: two-server covering-code cube PIR (CGKS, d = 3) at exact concrete costs (rules.md revision 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the closed-form expressions of the cost
theorem in proof.md (section 0), lists the native point, and contains a small-case test (small_case_test) that
builds every circuit gate by gate at small parameters, checks that the built circuits have exactly the closed-form
gate counts, simulates the whole protocol on every index for sampled coin strings and several databases, and runs
a single-gate replacement scan ({0, 1, a, NOT a, b, NOT b}) on every built circuit.

Parameters: cm in {1, 9}; e1, e2, e3 >= 2 with e1 + e2 + e3 >= 15; N1 = cm 2^e1, N2 = 2^e2, N3 = 2^e3;
n0 = N1 N2 N3; m = N1 + N2 + N3; w = 32768.
    per server (both identical):
      S = n0,  R = B = n0 / w,  U = n0,  GP = 0,  Cq = Ca = m,
      GA = 4 n0 + 4 N1 N2 - m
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
            val = dict(base)
            val[g] = repl
            for i in order:
                if i <= g:
                    continue
                ndi = nodes[i]
                if ndi[0] == "g":
                    val[i] = _slice(ndi[1], val[ndi[2]], val[ndi[3]], mask)
                else:
                    val[i] = ~val[ndi[1]] & mask
            if [val[o] if o >= 0 else (0 if o == ZERO else mask) for o in outputs] == want:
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


def cube_GA(cm, e1, e2, e3):
    N1, N2, N3 = cm * 2 ** e1, 2 ** e2, 2 ** e3
    return 4 * N1 * N2 * N3 + 4 * N1 * N2 - N1 - N2 - N3


def cube_GQ(cm, e1, e2, e3):
    return DecTop(cm, e1) + Dec(e2) + Dec(e3) + cm * 2 ** e1 + 2 ** e2 + 2 ** e3


def cube_GR(cm, e1, e2, e3):
    return 3 * (cm * 2 ** e1 + 2 ** e2 + 2 ** e3) - 1


def cube_point(cm, e1, e2, e3, w=W):
    if cm not in CM_ALLOWED or min(e1, e2, e3) < 2 or 2 ** (e1 + e2 + e3) % w:
        raise ValueError("needs cm in {1, 9}, e_k >= 2 and w | 2^(e1+e2+e3)")
    n0 = cm * 2 ** (e1 + e2 + e3)
    m = cm * 2 ** e1 + 2 ** e2 + 2 ** e3
    server = dict(S=n0, R=n0 // w, B=n0 // w, U=n0, GA=cube_GA(cm, e1, e2, e3), GP=0, Cq=m, Ca=m)
    return dict(family="covering-code-cube", params=dict(cm=cm, e1=e1, e2=e2, e3=e3), n0=n0,
                servers=[dict(server), dict(server)], GQ=cube_GQ(cm, e1, e2, e3), GR=cube_GR(cm, e1, e2, e3),
                kc="perfect", kp="perfect")


def cell(cm, e1, e2, e3, j1, j2, j3):
    """Bit position of cell (j1, j2, j3): i = j3 + N3 (j2 + N2 j1)."""
    return j3 + (2 ** e3) * (j2 + (2 ** e2) * j1)


def cube_build_answer(cm, e1, e2, e3):
    """Answer circuit of one server (both servers use the same circuit). Inputs: the n0 stored bits in position
    order (the outputs of the n0 / w read nodes), then the query T1 (N1 bits), T2 (N2), T3 (N3).
    Outputs z1 (N1 bits), z2 (N2), z3 (N3):
      y[j1, j2] = XOR_j3 (T3[j3] AND x[j1, j2, j3])             (N3 ANDs, N3 - 1 XORs, chain in j3 order)
      z1[j1]    = XOR_j2 (T2[j2] AND y[j1, j2])                 (N2 ANDs, N2 - 1 XORs)
      z2[j2]    = XOR_j1 (T1[j1] AND y[j1, j2])                 (N1 ANDs, N1 - 1 XORs)
      M[j1, j2] = T1[j1] AND T2[j2]                             (1 AND)
      z3[j3]    = XOR_(j1, j2) (M[j1, j2] AND x[j1, j2, j3])    (N1 N2 ANDs, N1 N2 - 1 XORs, row-major order)"""
    N1, N2, N3 = cm * 2 ** e1, 2 ** e2, 2 ** e3
    c = Circuit()
    x = [c.input() for _ in range(N1 * N2 * N3)]
    T1 = [c.input() for _ in range(N1)]
    T2 = [c.input() for _ in range(N2)]
    T3 = [c.input() for _ in range(N3)]

    def xor_chain(terms):
        acc = terms[0]
        for t_ in terms[1:]:
            acc = c.XOR(acc, t_)
        return acc
    y = {}
    for j1 in range(N1):
        for j2 in range(N2):
            y[j1, j2] = xor_chain([c.AND(T3[j3], x[cell(cm, e1, e2, e3, j1, j2, j3)]) for j3 in range(N3)])
    z1 = [xor_chain([c.AND(T2[j2], y[j1, j2]) for j2 in range(N2)]) for j1 in range(N1)]
    z2 = [xor_chain([c.AND(T1[j1], y[j1, j2]) for j1 in range(N1)]) for j2 in range(N2)]
    M = {(j1, j2): c.AND(T1[j1], T2[j2]) for j1 in range(N1) for j2 in range(N2)}
    z3 = [xor_chain([c.AND(M[j1, j2], x[cell(cm, e1, e2, e3, j1, j2, j3)]) for j1 in range(N1) for j2 in range(N2)])
          for j3 in range(N3)]
    return c, x, (T1, T2, T3), z1 + z2 + z3


def cube_build_query(cm, e1, e2, e3):
    """Query circuit. Inputs: the index bits (LSB first: i3 = bits 0..e3-1, i2 = next e2, i1 = top e1), then the
    coins T1, T2, T3. Outputs q1 = (T1, T2, T3) (wires) and q2 = (T1 XOR dec1, T2 XOR dec2, T3 XOR dec3), where
    dec_k is the full decoder of i_k (build_decoder)."""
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
                b = x[cell(cm, e1, e2, e3, j1, j2, j3)]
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


def cube_small_test(cases=SMALL_CASES, w_test=4):
    """For every case (proof.md section 6):
    (1) build the answer circuit, check GA, check z1, z2, z3 against the direct definition (_direct_z) on 512
        queries (including all-zeros and all-ones) for 9 databases, and scan it;
    (2) build the query circuit, check GQ, check q1, q2 and the state lines on every index and every coin string
        (exhaustive when m <= 12, otherwise 128 strings including all-zeros and all-ones), check (m <= 12) that
        q2 runs over all 2^m strings exactly once for every index, and scan it;
    (3) build the reconstruction circuit, check GR, and run the whole protocol on every index, a sample of the
        coin strings of (2) and the 9 databases (queries from the query circuit, answers from _direct_z, which (1)
        showed equal to the answer circuit), asserting that the reconstruction circuit outputs x_i; scan it."""
    checked = 0
    h = 0x9E3779B97F4A7C15
    for cm, e1, e2, e3 in cases:
        N = [cm * 2 ** e1, 2 ** e2, 2 ** e3]
        n0 = N[0] * N[1] * N[2]
        m = sum(N)
        pt = cube_point(cm, e1, e2, e3, w=w_test)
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
        # ---- (1) answer circuit
        ca, xw, Tw, zouts = cube_build_answer(cm, e1, e2, e3)
        assert ca.size(zouts) == pt["servers"][0]["GA"], ("GA", cm, e1, e2, e3, ca.size(zouts))
        Ts = coin_strings(m, exhaustive=False, count=512)
        execs = [(xx, T) for xx in dbs for T in Ts]
        E = len(execs)
        mask = (1 << E) - 1
        cols = [_col([xx[q] for (xx, T) in execs]) for q in range(n0)]
        cols += [_col([(T >> b) & 1 for (xx, T) in execs]) for b in range(m)]
        zv = evaluate_sliced(ca, cols, zouts, mask)
        for e, (xx, T) in enumerate(execs):
            Tl = [(T >> b) & 1 for b in range(m)]
            TT = (Tl[:N[0]], Tl[N[0]:N[0] + N[1]], Tl[N[0] + N[1]:])
            z1, z2, z3 = _direct_z(cm, e1, e2, e3, xx, TT)
            got = [(zv[q] >> e) & 1 for q in range(m)]
            assert got == z1 + z2 + z3, ("answer", cm, e1, e2, e3)
        assert single_gate_scan(ca, cols, zouts, mask) == [], ("GA scan", cm, e1, e2, e3)
        checked += E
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
    return cube_small_test()


# ----------------------------------------------------------------------------- native points and nominations
PARAMS = [(9, 14, 18, 18)]


def _pid(cm, e1, e2, e3):
    return f"cube{e1}_{e2}_{e3}" if cm == 1 else f"cube{cm}x{e1}_{e2}_{e3}"


def native_points(w=W):
    return [dict(cube_point(cm, e1, e2, e3, w), id=_pid(cm, e1, e2, e3)) for cm, e1, e2, e3 in PARAMS]


def nominations(k=16):
    """No direct sum is nominated: the single native point is used with the pad conversion."""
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
        checked = cube_small_test()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "executions_checked": checked,
                           "cases": SMALL_CASES}))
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
