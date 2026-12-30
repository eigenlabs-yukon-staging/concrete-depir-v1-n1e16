"""Cost script: parity-split forwarding cube with t in {5, 6} rows per group (rules.md revision 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the closed-form expressions of the cost
theorem in proof.md (section 0), lists the native points and the nominated direct sum, and contains a small-case
test (small_case_test) that builds every circuit gate by gate at small parameters (with a reduced block width w),
checks that the built circuits have exactly the closed-form gate counts, simulates the whole protocol on every
index (every coin string when there are at most 10 coins, 256 otherwise) and several databases, and runs a
single-gate replacement scan ({0, 1, a, NOT a, b, NOT b}) on every built circuit; listed_count_check builds the
circuits of the listed points at the real w = 32768 and checks their counts.

Block width: w = 2^omega (w = 32768, omega = 15, at the listed points).

Family PF, parameters t in {5, 6}, s >= 0; t rows per group, G = 2^s groups, n0 = t G w (index: omega + s + 3 bits,
the row d being the top 3 bits, d in [t]):
    per server: S = 2^(t-1) G w, R = B = G, U = G w, GA = 0, Cq = (t - 1) G, Ca = G w
                GP1 = G w (2^(t-1) - t + 2^(t-2)),  GP2 = G w (2^(t-1) - t + 2^(t-2) - 1)
    client:     GQ = Dec(s) + DecR(t) + [s >= 1] (t - 1) G + (t - 1) G,   DecR(5) = 5, DecR(6) = 6
                GR = G w + 3 (G w - 1)
    where Dec(0) = Dec(1) = 0, Dec(k) = 2^k + Dec(ceil(k/2)) + Dec(floor(k/2)) for k >= 2.
    errors:     perfect / perfect
(The PF parameter s of proof.md is named j in the code below; j there never denotes a server.)
"""

W = 32768
OMEGA = 15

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

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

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


def build_mux_tree(c, leaves, sel_bits):
    """Select leaves[v] (v = value of sel_bits, LSB first) with a complete binary tree of 2-way multiplexers:
    level l pairs entries (2e, 2e + 1) with select bit l. len(leaves) must be 2^len(sel_bits)."""
    items = list(leaves)
    for l in range(len(sel_bits)):
        items = [c.MUX(sel_bits[l], items[2 * e], items[2 * e + 1]) for e in range(len(items) // 2)]
    assert len(items) == 1
    return items[0]


# ----------------------------------------------------------------------------- family PF (parity-split cube)
def parity(u):
    return bin(u).count("1") & 1


def pf_GP(t, G, w, server):
    base = 2 ** (t - 1) - t + 2 ** (t - 2)
    return G * w * (base if server == 1 else base - 1)


T_ALLOWED = (5, 6)
DEC_R = {5: 5, 6: 6}      # gates of build_dec_rows(t): the lines [d = p], p < t - 1, for d in [0, t)


def pf_GQ(t, j):
    G = 2 ** j
    return Dec(j) + DEC_R[t] + (1 if j >= 1 else 0) * (t - 1) * G + (t - 1) * G


def pf_GR(j, w=W):
    G = 2 ** j
    return G * w + 3 * (G * w - 1)


def pf_point(t, j, w=W):
    if t not in T_ALLOWED or j < 0:
        raise ValueError("PF here needs t in {5, 6}, j >= 0")
    G = 2 ** j
    S = 2 ** (t - 1) * G * w
    s1 = dict(S=S, R=G, B=G, U=G * w, GA=0, GP=pf_GP(t, G, w, 1), Cq=(t - 1) * G, Ca=G * w)
    s2 = dict(S=S, R=G, B=G, U=G * w, GA=0, GP=pf_GP(t, G, w, 2), Cq=(t - 1) * G, Ca=G * w)
    return dict(family="parity-split-cube", params=dict(t=t, j=j, G=G), n0=t * G * w, servers=[s1, s2],
                GQ=pf_GQ(t, j), GR=pf_GR(j, w), kc="perfect", kp="perfect")


def build_dec_rows(c, b, t):
    """Lines [d = p] for p = 0 .. t - 2 of a 3-bit value d = b0 + 2 b1 + 4 b2 known to lie in [0, t), t in {5, 6}
    (the line for p = t - 1 is not needed). On the domain:
      t = 5 (d in 0..4; b2 = 1 only for d = 4):  [d=0] = (NOT b0 AND NOT b1) AND NOT b2,  [d=1] = b0 AND NOT b1,
                                                  [d=2] = NOT b0 AND b1,  [d=3] = b0 AND b1          (5 gates)
      t = 6 (d in 0..5; b1 b2 = 0):              n = NOT b1 AND NOT b2,  [d=0] = n AND NOT b0,  [d=1] = n AND b0,
                                                  [d=2] = NOT b0 AND b1,  [d=3] = b0 AND b1,  [d=4] = NOT b0 AND b2
                                                                                                       (6 gates)"""
    b0, b1, b2 = b
    nb0, nb1, nb2 = c.NOT(b0), c.NOT(b1), c.NOT(b2)
    if t == 5:
        return [c.AND(c.AND(nb0, nb1), nb2), c.AND(b0, nb1), c.AND(nb0, b1), c.AND(b0, b1)]
    n = c.AND(nb1, nb2)
    return [c.AND(n, nb0), c.AND(n, b0), c.AND(nb0, b1), c.AND(b0, b1), c.AND(nb0, b2)]


def pf_stored_form(t, u, server):
    """The set of rows (subset of [t]) whose XOR server `server` stores at in-group offset u in [2^(t-1)]."""
    rows = {p for p in range(t - 1) if (u >> p) & 1}
    top = parity(u) if server == 1 else 1 - parity(u)
    if top:
        rows.add(t - 1)
    return rows


def pf_build_preprocess(t, server):
    """Preprocessing of one group, one bit position: inputs X_0 .. X_{t-1} (bit b of the group's t rows),
    outputs the 2^(t-1) stored bits at offsets u = 0 .. 2^(t-1) - 1 of server `server`.
    Sigma_u = XOR of X_p over the set bits p of u (u in [2^(t-1)]) is built for |u| >= 2 as
    Sigma_{u minus its highest bit} XOR X_{highest bit}; then the stored bit is Sigma_u, or Sigma_u XOR X_{t-1}
    when the stored form contains row t-1 (server 1: u odd parity; server 2: u even parity)."""
    c = Circuit()
    X = [c.input() for _ in range(t)]
    sig = {0: ZERO}
    for u in range(1, 2 ** (t - 1)):
        hb = u.bit_length() - 1
        sig[u] = c.XOR(sig[u ^ (1 << hb)], X[hb])
    outs = []
    for u in range(2 ** (t - 1)):
        top = (t - 1) in pf_stored_form(t, u, server)
        outs.append(c.XOR(sig[u], X[t - 1]) if top else sig[u])
    return c, X, outs


def pf_build_query(t, j, w=W):
    """Query circuit of PF: inputs the index bits (omega + j + 3 of them, LSB first: copy bit c, group g, row d)
    and the (t - 1) G coins u[g][p]; outputs q1 = u (wires) and q2[g][p] = u[g][p] XOR lambda[g][p] where
    lambda[g][p] = [g_i = g] AND [d_i = p] (p < t - 1): decoder of g (j bits), build_dec_rows(t) for d, one AND
    per (g, p) (none when j = 0), one XOR per (g, p)."""
    G = 2 ** j
    omega = w.bit_length() - 1
    c = Circuit()
    idx = [c.input() for _ in range(omega + j + 3)]
    coins = [[c.input() for _ in range(t - 1)] for _ in range(G)]
    gbits, dbits = idx[omega:omega + j], idx[omega + j:]
    decg = build_decoder(c, gbits)
    decd = build_dec_rows(c, dbits, t)
    q1 = [coins[g][p] for g in range(G) for p in range(t - 1)]
    q2 = []
    for g in range(G):
        for p in range(t - 1):
            lam = c.AND(decg[g], decd[p]) if j >= 1 else decd[p]
            q2.append(c.XOR(coins[g][p], lam))
    return c, idx, coins, q1, q2


def pf_build_reconstruct(t, j, w=W):
    """Reconstruction of PF: inputs the index bits, then server 1's answer (G blocks of w bits, group order),
    then server 2's; output bit c of A_{g_i} XOR B_{g_i}: XOR the answers bitwise (G w gates), then a mux tree
    over the G w bits with select bits (c, g) (the low omega + j index bits): 3 (G w - 1) gates."""
    G = 2 ** j
    omega = w.bit_length() - 1
    c = Circuit()
    idx = [c.input() for _ in range(omega + j + 3)]
    A = [c.input() for _ in range(G * w)]
    B = [c.input() for _ in range(G * w)]
    Xs = [c.XOR(x, y) for x, y in zip(A, B)]
    out = build_mux_tree(c, Xs, idx[:omega + j])
    return c, idx, A, B, out


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
def _lcg(h):
    return (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)


PF_SMALL_CASES = ((2, 5, 0), (4, 5, 0), (2, 6, 0), (4, 6, 0), (2, 5, 1), (2, 6, 1), (4, 5, 1), (2, 5, 2), (2, 6, 2))


def _coin_strings(ncoin):
    """All coin strings when there are at most 10 coins, otherwise 256 of them (including all-zeros, all-ones)."""
    if ncoin <= 10:
        return list(range(2 ** ncoin))
    out, h = {0, 2 ** ncoin - 1}, 0x9E3779B97F4A7C15 ^ ncoin
    while len(out) < 256:
        h = _lcg(h)
        out.add((h >> 13) % (2 ** ncoin))
    return sorted(out)


def pf_small_test(cases=PF_SMALL_CASES):
    """PF at block width w, a, j: build the preprocessing circuits (both servers), query circuit and
    reconstruction circuit; check each against its closed form; simulate the whole protocol on every index,
    every coin string and several databases; and run the single-gate scan on every circuit."""
    checked = 0
    h = 0x243F6A8885A308D3
    for w, t, j in cases:
        a = t       # label used in the assertion messages below
        G = 2 ** j
        omega = w.bit_length() - 1
        pt = pf_point(t, j, w)
        n0 = pt["n0"]
        assert n0 == t * G * w and 2 ** (omega + j + 2) < n0 <= 2 ** (omega + j + 3)
        # --- preprocessing, per group and bit position (both servers)
        pre = {}
        for server in (1, 2):
            cp, X, outs = pf_build_preprocess(t, server)
            assert cp.size(outs) * G * w == pt["servers"][server - 1]["GP"], ("PF GP", w, a, j, server)
            # exhaustive over all 2^t values of the t row bits
            mask = (1 << (2 ** t)) - 1
            cols = [sum(((v >> p) & 1) << v for v in range(2 ** t)) for p in range(t)]
            vals = evaluate_sliced(cp, cols, outs, mask)
            for u in range(2 ** (t - 1)):
                rows = pf_stored_form(t, u, server)
                want = sum((parity(sum(((v >> p) & 1) << p for p in rows)) << v) for v in range(2 ** t))
                assert vals[u] == want, ("PF stored form", w, a, j, server, u)
            assert single_gate_scan(cp, cols, outs, mask) == [], ("PF GP scan", w, a, j, server)
            pre[server] = (cp, X, outs)
        # --- query circuit: exhaustive over all indices and all coin strings
        cq, idxq, coins, q1, q2 = pf_build_query(t, j, w)
        assert cq.size(q1 + q2) == pt["GQ"], ("PF GQ", w, a, j, cq.size(q1 + q2), pt["GQ"])
        ncoin = (t - 1) * G
        zs = _coin_strings(ncoin)
        execs = [(i, z) for i in range(n0) for z in zs]
        E = len(execs)
        mask = (1 << E) - 1
        cols = [sum(((i >> b) & 1) << e for e, (i, z) in enumerate(execs)) for b in range(len(idxq))]
        cols += [sum(((z >> m) & 1) << e for e, (i, z) in enumerate(execs)) for m in range(ncoin)]
        qv = evaluate_sliced(cq, cols, q1 + q2, mask)
        for e, (i, z) in enumerate(execs):
            gi, di = (i >> omega) % G, i >> (omega + j)
            for g in range(G):
                for p in range(t - 1):
                    m = g * (t - 1) + p
                    assert (qv[m] >> e) & 1 == (z >> m) & 1
                    assert (qv[ncoin + m] >> e) & 1 == ((z >> m) & 1) ^ (1 if (g == gi and p == di) else 0)
        assert single_gate_scan(cq, cols, q1 + q2, mask) == [], ("PF GQ scan", w, a, j)
        # --- reconstruction and end to end: every index, every coin string, several databases
        cr, idxr, A, B, out = pf_build_reconstruct(t, j, w)
        assert cr.size([out]) == pt["GR"], ("PF GR", w, a, j)
        dbs = []
        for trial in range(6):
            x = []
            for _ in range(n0):
                h = _lcg(h)
                x.append((h >> 29) & 1)
            dbs.append(x)
        dbs.append([1] * n0)
        if n0 <= 16:
            dbs += [[1 if q == e else 0 for q in range(n0)] for e in range(n0)]     # every unit database
        rexecs = []
        for x in dbs:
            # rows: row (g, d) holds x[w (g + G d) + c], c in [w]
            def row(g, d):
                return [x[w * (g + G * d) + cc] for cc in range(w)]
            # stored structures, block by block (block g 2^(t-1) + u)
            store = {}
            for server in (1, 2):
                blocks = []
                for g in range(G):
                    for u in range(2 ** (t - 1)):
                        rows = pf_stored_form(t, u, server)
                        blk = [0] * w
                        for d in rows:
                            blk = [bb ^ rr for bb, rr in zip(blk, row(g, d))]
                        blocks.append(blk)
                store[server] = blocks
            for (i, z) in execs:
                qa = [(z >> (g * (t - 1))) & ((1 << (t - 1)) - 1) for g in range(G)]
                gi, di = (i >> omega) % G, i >> (omega + j)
                qb = list(qa)
                if di < t - 1:
                    qb[gi] ^= 1 << di
                ans1 = [bit for g in range(G) for bit in store[1][g * 2 ** (t - 1) + qa[g]]]
                ans2 = [bit for g in range(G) for bit in store[2][g * 2 ** (t - 1) + qb[g]]]
                rexecs.append((i, ans1, ans2, x[i]))
        RE = len(rexecs)
        rmask = (1 << RE) - 1
        rcols = [sum(((i >> b) & 1) << e for e, (i, a1, a2, xi) in enumerate(rexecs)) for b in range(len(idxr))]
        rcols += [sum(a1[q] << e for e, (i, a1, a2, xi) in enumerate(rexecs)) for q in range(G * w)]
        rcols += [sum(a2[q] << e for e, (i, a1, a2, xi) in enumerate(rexecs)) for q in range(G * w)]
        got = evaluate_sliced(cr, rcols, [out], rmask)[0]
        want = sum(xi << e for e, (i, a1, a2, xi) in enumerate(rexecs))
        assert got == want, ("PF end-to-end", w, a, j)
        assert single_gate_scan(cr, rcols, [out], rmask) == [], ("PF GR scan", w, a, j)
        # --- privacy (exact, when all coin strings are enumerated, i.e. at most 10 coins): for every index, the q2
        # values computed BY THE QUERY CIRCUIT (qv above) run over all 2^((t-1) G) strings exactly once as the coin
        # string does (q1 is the coin string itself), so both servers' queries are uniform for every index
        if ncoin <= 10:
            for i in range(n0):
                q2_strings = set()
                for e, (ii, z) in enumerate(execs):
                    if ii == i:
                        q2_strings.add(tuple((qv[ncoin + mm] >> e) & 1 for mm in range(ncoin)))
                assert len(q2_strings) == 2 ** ncoin, ("PF privacy", w, a, j, i)
        checked += E + RE
    return checked


def small_case_test():
    """All small-case tests plus the closed-form checks at the listed points; returns the execution count."""
    total = pf_small_test()
    listed_count_check()
    return total


# ----------------------------------------------------------------------------- native points and nominations
PF_PARAMS = [(5, 0), (6, 0)]          # (t, j): G = 2^j groups of t rows; n0 = 5 w and 6 w


def native_points(w=W):
    return [dict(pf_point(t, j, w), id=f"pf{t}g{j}") for t, j in PF_PARAMS]


def _sum_S(nx_S, ny_S, a, b, w=W):
    al = lambda s: w * ((s + w - 1) // w)
    return a * al(nx_S) + (b - 1) * al(ny_S) + ny_S


def nominations(k=16, w=W):
    """Direct sum (X = pf5g0, a copies; Y = pf6g0, b copies) at n = 10^k for the storage budget sigma = 4: the
    largest b such that, with a = ceil((n - b n0_Y) / n0_X) (the fewest X copies covering the rest), the storage
    S = a S_X + b S_Y (both multiples of w) is at most 4 n."""
    n = 10 ** k
    X, Y = pf_point(5, 0, w), pf_point(6, 0, w)
    nX, nY = X["n0"], Y["n0"]
    SX, SY = X["servers"][0]["S"], Y["servers"][0]["S"]
    best, lo, hi = None, 1, n // nY
    while lo <= hi:                           # S is increasing in b (S_Y / n0_Y > S_X / n0_X)
        mid = (lo + hi) // 2
        a = -(-(n - mid * nY) // nX)
        if a >= 1 and _sum_S(SX, SY, a, mid, w) <= 4 * n:
            best, lo = (a, mid), mid + 1
        else:
            hi = mid - 1
    return [dict(n=n, X="pf5g0", a=best[0], Y="pf6g0", b=best[1])] if best else []


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["id"], "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"],
                  "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]),
                  "P=%d" % max(sv["S"] + sv["GP"] for sv in p["servers"]))
        print(nominations())
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        pf = pf_small_test()
        listed = listed_count_check()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "pf_executions": pf,
                           "listed_count_check": listed}))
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



def listed_count_check(w=W):
    """Build the circuits of the listed native points at the real block width w = 32768 (query, both
    preprocessing circuits, reconstruction) and check their gate counts against the closed forms."""
    rows = []
    for t, j in PF_PARAMS:
        G = 2 ** j
        pt = pf_point(t, j, w)
        cq, _, _, q1, q2 = pf_build_query(t, j, w)
        assert cq.size(q1 + q2) == pt["GQ"]
        checked = ["GQ"]
        for server in (1, 2):
            cp, _, outs = pf_build_preprocess(t, server)
            assert cp.size(outs) * G * w == pt["servers"][server - 1]["GP"]
            checked.append(f"GP{server}")
        cr, _, _, _, out = pf_build_reconstruct(t, j, w)
        assert cr.size([out]) == pt["GR"]
        checked.append("GR")
        del cr
        rows.append({"point": f"pf{t}g{j}", "checked": checked, "GQ": pt["GQ"], "GR": pt["GR"]})
    return rows


if __name__ == "__main__":
    _yukon_entrypoint()
