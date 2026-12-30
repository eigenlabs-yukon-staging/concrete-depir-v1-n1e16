# Low-storage degree-1 two-server PIR: split download and the parity-split forwarding cube

> Written against `rules.md` revision 6.4, sections 2 to 8. Two scheme families for the low-storage regime
> (`S ≤ 4n`), where the finite-difference points of the starter have no candidate (all of them have
> `S ≥ 10.27 n` at `n = 10^16`):
>
> * **SD (split download):** each server stores one half of the database and forwards it; `S = n0/2`, `W = n0/2`.
> * **PF (parity-split forwarding cube):** groups of `t = 2^a` rows; server 1 stores the XORs of the
>   even-weight subsets of each group's rows, server 2 those of the odd-weight subsets; each server reads one block
>   per group at an address given by its query and forwards it. `S = (2^(t−1)/t)·n0`, `W = n0/t`, no server gates.
>
> Every cost is exact for the circuits described; correctness and privacy are perfect. `costs.py` evaluates the
> theorem, lists 3 native points and 3 nominated direct sums at `n = 10^16`, and its small-case test builds every
> circuit gate by gate and simulates the whole protocol.

Notation. `w = 32768 = 2^15` (one block), `ω = 15`. `[N] = {0, …, N−1}`. Bits are numbered from the least
significant (bit 0). `par(u)` is the parity of the number of 1 bits of the integer `u`. `e_p` is the integer `2^p`.
`⊕` is XOR (bitwise on blocks). All gates are 2-input gates of cost 1 (rules §3); a gate may read a wire negated,
the negation being part of its truth table (no separate NOT gate is ever used).

## 0. The theorem

**Theorem.** Let `w = 32768`.

**(SD)** For every integer `k ≥ 16` there is a two-server PIR scheme for `n0 = 2^k` bits with perfect correctness
and perfect privacy whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` | `2^(k−1)` |
| `R_j`, `B_j` | `2^(k−1)/w = 2^(k−16)` |
| `U_j` | `2^(k−1)` |
| `G_A,j` | `0` |
| `G_P,j` | `0` |
| `C_q,j` | `0` |
| `C_a,j` | `2^(k−1)` |

and, for the client, `G_Q = 0` and `G_R = 3·(2^k − 1)`.

**(PF)** For all integers `a ≥ 1` and `s ≥ 0`, put `t = 2^a` and `G = 2^s`. There is a two-server PIR scheme for
`n0 = t·G·w` bits with perfect correctness and perfect privacy whose circuits have

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` | `2^(t−1)·G·w` | `2^(t−1)·G·w` |
| `R_j`, `B_j` | `G` | `G` |
| `U_j` | `G·w` | `G·w` |
| `G_A,j` | `0` | `0` |
| `G_P,j` | `G·w·(2^(t−1) − t + 2^(t−2))` | `G·w·(2^(t−1) − t + 2^(t−2) − 1)` |
| `C_q,j` | `(t − 1)·G` | `(t − 1)·G` |
| `C_a,j` | `G·w` | `G·w` |

and, for the client,

    G_Q = Dec(s) + DecT(a) + [s ≥ 1]·(t − 1)·G + (t − 1)·G,
    G_R = G·w + 3·(G·w − 1),

where `Dec(0) = Dec(1) = 0`, `Dec(κ) = 2^κ + Dec(⌈κ/2⌉) + Dec(⌊κ/2⌋)` for `κ ≥ 2`, `DecT(1) = 0` and
`DecT(a) = Dec(a) − 1` for `a ≥ 2`. (`[s ≥ 1]` is 1 if `s ≥ 1` and 0 otherwise. The letter `j` is reserved for the server index.)

Hence the scored costs of a native point are

    SD:  W = 2^(k−1),  S = 2^(k−1),  C = 2^(k−1),  L = 3·(2^k − 1),  P = 2^(k−1);
    PF:  W = w·G = n0/t,  S = 2^(t−1)·G·w,  C = (t − 1)·G + G·w,  L = G_Q + G_R,
         P = 2^(t−1)·G·w + G·w·(2^(t−1) − t + 2^(t−2)),

with error bounds `ε_c = ε_p = 0` (perfect), declared as `kc = kp = "perfect"`.

## 1. The schemes

### 1.1 SD: split download

**Index.** `i ∈ [2^k]` arrives on `ℓ = k` wires (`n0 = 2^k`, so `⌈log₂ n0⌉ = k`).

**Structures.** Server 1 stores `DS_1 = x[0 .. 2^(k−1))` and server 2 stores `DS_2 = x[2^(k−1) .. 2^k)`, bit `b` of
`DS_j` at position `b`. Each is `2^(k−1)` bits, a whole number `2^(k−16)` of blocks (`k ≥ 16`). Preprocessing
writes the bits; it has no gates.

**Query.** Both queries are empty (`C_q,j = 0`); the client uses no coins and computes nothing (`G_Q = 0`).

**Answer.** Server `j` has `2^(k−16)` read nodes, read node `β` at constant address `β` (offset: the empty wire
vector, base `β`), and its answer is the concatenation of their outputs in order: `DS_j` itself,
`C_a,j = 2^(k−1)` bits, no gates.

**Reconstruction.** The client feeds the `2^k` bits `A ‖ B` (server 1's answer, then server 2's: this is `x`) to a
multiplexer tree with select bits `i_0, …, i_(k−1)` (§4.1) and outputs its result, `x_i`.

### 1.2 PF: parity-split forwarding cube

**Index and rows.** `i ∈ [n0]`, `n0 = t·G·w = 2^(ω + s + a)`, arrives on `ℓ = ω + s + a` wires. Write
`i = c + w·g + w·G·d` with `c ∈ [w]` (bits `0 .. ω−1`), `g ∈ [G]` (bits `ω .. ω+s−1`) and `d ∈ [t]` (bits
`ω+s .. ω+s+a−1`); all three are wiring. Row `(g, d)` is the `w`-bit string `X_{g,d} = x[w·(g + G·d) .. w·(g + G·d) + w)`,
so `x_i` is bit `c` of row `(g, d)`. Group `g` consists of the `t` rows `X_{g,0}, …, X_{g,t−1}`.

**Stored forms.** For `u ∈ [2^(t−1)]` define the row sets

    F_1(u) = {p < t − 1 : bit p of u is 1} ∪ ({t − 1} if par(u) = 1),
    F_2(u) = {p < t − 1 : bit p of u is 1} ∪ ({t − 1} if par(u) = 0).

Viewing a row set as a vector `σ ∈ {0,1}^t`, `F_1` runs over all `2^(t−1)` even-weight vectors and `F_2` over all
`2^(t−1)` odd-weight vectors, each exactly once (the first `t−1` coordinates are `u`, the last is forced by the
parity).

**Structures (layout).** Server `j` stores `G·2^(t−1)` blocks; block number `g·2^(t−1) + u` (`g ∈ [G]`,
`u ∈ [2^(t−1)]`) holds the bitwise XOR `⊕_{p ∈ F_j(u)} X_{g,p}` (the all-zero block when `F_j(u) = ∅`, which happens
only for server 1, `u = 0`). So `S_j = 2^(t−1)·G·w`, a whole number of blocks, and every block is one record.

**Query.** The client draws `(t − 1)·G` independent uniform coins `u_{g,p}` (`g ∈ [G]`, `p < t − 1`) and sends

    q_1[g, p] = u_{g,p},        q_2[g, p] = u_{g,p} ⊕ λ_{g,p},   λ_{g,p} = [g = g_i] ∧ [d_i = p].

So `q_2 = q_1` except that, if `d_i < t − 1`, bit `(g_i, d_i)` is flipped; if `d_i = t − 1`, `q_2 = q_1`. Both
messages are `(t − 1)·G` bits; `u_g` denotes the `(t − 1)`-bit integer with bits `u_{g,0}, …, u_{g,t−2}` and
`q_j[g]` likewise.

**Answer.** Server `j` has `G` read nodes; read node `g` has constant base `g·2^(t−1)` and offset the `t − 1` wires
`q_j[g, 0..t−2]` (bit `p` of the offset is `q_j[g, p]`), so it reads block `g·2^(t−1) + q_j[g]`, which lies in
`[0, S_j/w)`. The answer is the concatenation of the `G` blocks read, in order of `g`: `C_a,j = G·w` bits, no gates.

**Reconstruction.** With `A_g` and `B_g` the blocks that servers 1 and 2 returned for group `g`, the client outputs
bit `c` of `A_{g_i} ⊕ B_{g_i}` (circuit in §4.2).

## 2. Correctness

**SD.** `A ‖ B = x`, and the multiplexer tree outputs leaf `i` of its `2^k` leaves for every `i ∈ [2^k]`
(§4.1), which is `x_i`. Correctness is perfect.

**PF.** Fix `x`, `i = (c, g, d)` and the coins. For the group `g = g_i`, server 1 returns the block for `u = u_g`
and server 2 the block for `u' = q_2[g]`.

* If `d < t − 1`: `u' = u ⊕ e_d`. The low parts of `F_1(u)` and `F_2(u')` differ exactly in `p = d`. The row `t−1`
  is in `F_1(u)` iff `par(u) = 1`, and in `F_2(u')` iff `par(u') = 0`, i.e. iff `par(u) = 1` (flipping one bit
  flips the parity). So `F_1(u) △ F_2(u') = {d}`.
* If `d = t − 1`: `u' = u`. The low parts coincide, and row `t−1` is in exactly one of `F_1(u)`, `F_2(u)`. So
  `F_1(u) △ F_2(u') = {t − 1} = {d}`.

Therefore `A_g ⊕ B_g = ⊕_{p ∈ F_1(u) △ F_2(u')} X_{g,p} = X_{g,d}`, and its bit `c` is `x_i`. The reconstruction
circuit outputs exactly this bit (§4.2). Correctness is perfect for every database, index and coin string.

## 3. Privacy

Servers use no coins, and each server's view is its fixed structure plus its query (reads and answer are
deterministic functions of these).

**SD.** The queries are empty: every server's view is the same for all indices. Perfect privacy.

**PF.** `q_1` is the uniform coin string. `q_2 = q_1 ⊕ λ(i)` where `λ(i)` is a fixed vector for each index, so
`q_2` is uniform on `{0,1}^{(t−1)G}` for every index. For every database and every two indices each server's view
has the same distribution: privacy is perfect (statistical distance 0). Both bounds are exactly zero, so both are
declared `"perfect"` (rules §7).

## 4. Circuits and exact gate counts

The builder (`Circuit.gate` in `costs.py`, the same rules as the challenge's reference builder) folds constant
inputs, single-argument tables, `f(x, x)` and `f(x, ¬x)`, merges identical gates, and absorbs a negated input into
the consuming gate's truth table (so a negation never costs a gate when it is consumed by a gate; no circuit below
has a negated output). Counts are the gates feeding an output. Every count below is a closed form; `costs.py`
additionally builds every circuit and asserts equality with the closed form (§6).

### 4.1 SD

**Answer, preprocessing, query:** no gates (§1.1). `R_j = B_j = 2^(k−16)` read nodes at the distinct constant
addresses `0, …, 2^(k−16) − 1`; every bit of every block read is an answer output, so `U_j = 2^(k−1)`.

**Reconstruction `G_R = 3·(2^k − 1)`.** A complete binary multiplexer tree: level `l = 0, …, k−1` pairs entries
`(2e, 2e+1)` of the previous level into `MUX(i_l, entry_{2e}, entry_{2e+1}) = entry_{2e} ⊕ (i_l ∧ (entry_{2e} ⊕
entry_{2e+1}))`, 3 gates. After level `l`, entry `e` equals leaf `2^(l+1)·e + (i mod 2^(l+1))`; after level `k−1`
the single entry is leaf `i`. There are `2^k − 1` multiplexers. No gate has a constant input and no two gates have
the same inputs and function (each multiplexer reads its own two entries), so nothing folds or merges:
`G_R = 3·(2^k − 1)` exactly.

### 4.2 PF

**Answer:** no gates. `R_j = G` read nodes; their bases `g·2^(t−1)` and offsets `< 2^(t−1)` put them in disjoint
address ranges, so they address `G` distinct blocks on every execution: `B_j = G`. Every bit of every block read is
an answer output: `U_j = G·w`.

**Preprocessing `G_P,j`.** The circuit acts independently on each group `g` and each bit position `b ∈ [w]`; with
`X_p` = bit `b` of `X_{g,p}`:

1. For `u ∈ [2^(t−1)]` let `Σ_u = ⊕_{p : bit p of u is 1} X_p`. `Σ_0 = 0` (a constant). For `u ≥ 1` with highest set
   bit `h`, `Σ_u = Σ_{u − 2^h} ⊕ X_h`. When `u = 2^h` this is `0 ⊕ X_h`, which folds to the wire `X_h` (no gate);
   otherwise it is one XOR gate. Gates: the number of `u` with at least two set bits, `2^(t−1) − 1 − (t − 1) =
   2^(t−1) − t`.
2. The stored bit of server `j` at offset `u` is `Σ_u` if `t−1 ∉ F_j(u)` and `Σ_u ⊕ X_(t−1)` if `t−1 ∈ F_j(u)`.
   Server 1 needs the second form for the `2^(t−2)` offsets with `par(u) = 1` (all `u ≥ 1`): `2^(t−2)` gates.
   Server 2 needs it for the `2^(t−2)` offsets with `par(u) = 0`, among them `u = 0`, where `Σ_0 ⊕ X_(t−1)` folds to
   the wire `X_(t−1)`: `2^(t−2) − 1` gates. (For `t = 2`, `2^(t−2) = 1`.)

Every gate computes a different XOR of rows (the `Σ_u`, `|u| ≥ 2`, are distinct subsets of `{0..t−2}`; the forms
`Σ_u ⊕ X_(t−1)` are distinct subsets containing `t−1`), so no two gates merge, and no gate has a constant or a
repeated input except the folded cases above. Every gate feeds an output: a `Σ_u` with `|u| ≥ 2` is either stored
directly or feeds the stored `Σ_u ⊕ X_(t−1)`, by the parity rule of the server. Per group and bit position this is
`2^(t−1) − t + 2^(t−2)` gates for server 1 and `2^(t−1) − t + 2^(t−2) − 1` for server 2; times `G·w` this gives the
table. (Each stored bit is a wire of this circuit; storing costs 1 per bit and is counted in `P` through `S_j`.)

**Query `G_Q`.**

* `q_1 = u`: wiring, no gates.
* *Decoder of `g`.* `build_decoder` on the `s` bits of `g` returns the `G = 2^s` lines `[g_i = g]`: for `s = 0` the
  single line is the constant 1; for `s = 1` the lines are the literals `¬g_0, g_0` (no gate); for `s ≥ 2` it decodes
  the low `h = ⌈s/2⌉` bits and the high `⌊s/2⌋` bits recursively and ANDs every pair (low line, high line), line
  `v` being `low[v mod 2^h] ∧ high[v >> h]`. For `s ≥ 2` every line depends on all `s` bits and the `2^s` lines are
  distinct functions, so no gate folds or merges: `Dec(s)` gates, with the recursion of §0.
* *Decoder of `d`, without its last line.* The lines `[d_i = p]` for `p < t − 1`. For `a = 1` the only line is the
  literal `¬d_0` (no gate). For `a ≥ 2` the same split (low `⌈a/2⌉` bits, high `⌊a/2⌋` bits) with full sub-decoders
  and the `t − 1` top ANDs for `p = 0, …, t−2` (the AND for the all-ones value `p = t−1` is not built). Every
  sub-decoder line is still used: a low line `v_lo` is used by `p = (v_lo, v_hi)` for every high value if `v_lo` is
  not all ones, and for the high values other than all ones (there is at least one, the high half having at least
  one bit) if it is; likewise for high lines. So the count is `Dec(a) − 1 = DecT(a)`.
* *Lines `λ_{g,p}`.* For `s ≥ 1`, `λ_{g,p} = [g_i = g] ∧ [d_i = p]`: one AND for each of the `(t−1)·G` pairs (a
  literal input is read negated inside the AND's table); for `s = 0`, `λ_{0,p} = [d_i = p]` is a wire.
* *Masking.* `q_2[g, p] = u_{g,p} ⊕ λ_{g,p}`: one gate each, `(t − 1)·G` (for `a = 1`, `s = 0` the line is the
  literal `¬d_0` and the gate is an XNOR).

The `λ_{g,p}` are distinct, non-constant, and no two gates share inputs and function, so nothing merges or folds:
`G_Q = Dec(s) + DecT(a) + [s ≥ 1]·(t−1)·G + (t−1)·G`.

**Reconstruction `G_R = G·w + 3·(G·w − 1)`.** `Y_{g,b} = A_g[b] ⊕ B_g[b]` for all `g`, `b`: `G·w` gates. Then a
complete binary multiplexer tree (as in §4.1) over the `G·w = 2^(ω+s)` leaves `Y`, leaf number `b + w·g`, with select
bits the low `ω + s` index bits (`c`, then `g`): `G·w − 1` multiplexers, 3 gates each, outputting
`Y_{g_i, c} = (A_{g_i} ⊕ B_{g_i})[c]`. No constant inputs, all input pairs distinct: exact.

### 4.3 The scored costs

Collecting §4.1 and §4.2: `W = max_j (w·R_j + G_A,j)`, which is `w·2^(k−16) = 2^(k−1)` for SD and `w·G` for PF;
`S`, `C = C_q + C_a`, `L = G_Q + G_R` and `P = max_j (S_j + G_P,j)` (server 1 for PF) are as stated in §0.

## 5. No padding (rules §5)

1. **Stored bits.** SD: every stored bit is forwarded on every execution. PF: block `g·2^(t−1) + u` is read whenever
   `q_j[g] = u`, which has probability `2^(1−t) > 0` for every index (the queries are uniform, §3), and then every
   bit of it is an answer output. This includes server 1's all-zero block at `u = 0` (the XOR of the empty row set,
   a value of the encoding like the all-zero blocks of the starter's truth tables), which is read with probability
   `2^(1−t)` and forwarded; the client's reconstruction XOR consumes it (§4.2). By the formal test of rules §5
   kind 1 (the test defining `U_j`), a stored bit is padding only if on every execution it is not read or its wire
   feeds no gate, read address or output; every bit of this block is read on the executions with `q_1[g] = 0` and
   then feeds an answer output, so it is used. It is not metadata or junk: it is the value `⊕_{p ∈ ∅} X_{g,p}` of
   the encoding at the point `σ = 0`, exactly as the starter's truth tables store the (constant zero) values
   `f(y)` at the points `|y| < D`. For `t = 4` it is one block in eight of server 1's structure. No alignment gaps
   exist (every `S_j` is a multiple of `w`).
2. **Message bits.** SD has no query bits; every answer bit is the selected leaf for some index. PF: every query bit
   is an address bit of a read node; every answer bit `A_g[b]` (or `B_g[b]`) is consumed by the XOR `Y_{g,b}`, which
   is the output for the indices with `(g_i, c_i) = (g, b)`. No query or answer bit equals another bit of the same
   message on every execution (the `u_{g,p}` are independent coins; distinct answer bits are bits of distinct
   stored blocks or positions and differ for some database).
3. **Gates and reads.** *Reads:* every read node's output feeds answer outputs. *Preprocessing:* each gate's value
   is a distinct linear form `Y ⊕ X_h` of the row bits that appears with coefficient 1 in the stored output computed
   from it, and replacing it by `0, 1, Y, ¬Y, X_h` or `¬X_h` changes that stored output for some database.
   *Query:* the index is unrestricted on `[2^ℓ]` (`n0 = 2^ℓ`), so the decoder inputs range over all values; each
   decoder AND `low ∧ high` takes all four input combinations (and its replacement by `0, 1, low, ¬low, high, ¬high`
   changes the line, hence the query bits `q_2` it reaches through XORs with independent coins); each masking XOR
   has an independent uniform coin as one input. *Reconstruction:* along the multiplexer path to the output for an
   index with `(g_i, c_i) = (g, b)`, the output equals `Y_{g,b}`; the pair `(A_g[b], B_g[b])` takes the values
   `(0,0)` (zero database), `(0,1)` (`u_g = 0` for server 1, `x_i = 1`), `(1,0)` and `(1,1)` (a database whose only
   1 is bit `b` of row `(g, 0)`, `u_g = e_0`, so `A_g[b] = 1`, with `d_i = 0`, resp. `d_i ≠ 0`), so no replacement
   of a pairing XOR by `0, 1, a, ¬a, b, ¬b` preserves the output; multiplexer gates are irredundant because the
   leaves are independent database bits for a fixed index and coins. Mechanically, `costs.single_gate_scan` tries
   every replacement `{0, 1, a, ¬a, b, ¬b}` of every gate of every built circuit (both preprocessing circuits,
   query, reconstruction; SD reconstruction) in the small-case test, over all inputs (preprocessing: all `2^t` row
   values; query: all indices and all coin strings; reconstruction: all indices, all coin strings and at least
   seven databases, including every unit database when `n0 ≤ 16`) and finds no removable gate.
4. **Static duplicate reads:** none; the read nodes of a server address disjoint ranges.
5. **Error-only subcircuits:** none; both errors are zero.

## 6. Cost script and small-case tests (`costs.py`)

`costs.py` (standard library, exact integers) evaluates exactly the expressions of §0: `sd_point(k)`,
`pf_point(a, s)` (with `Dec`, `DecT`, `pf_GP`, `pf_GQ`, `pf_GR`), and nothing else. The counts are closed forms;
in addition the script builds every circuit described in §4 with the gate builder and checks the closed forms:

* `sd_small_test()` — SD at `(w, k) ∈ {(2,2), (2,3), (4,3), (4,4), (8,5)}`: builds the reconstruction circuit,
  asserts its size is `3·(2^k − 1)`, evaluates it on every index for 4 pseudo-random databases, the all-ones database
  and every unit database, and runs the single-gate scan.
* `pf_small_test()` — PF at `(w, a, s) ∈ {(2,1,0), (4,1,0), (2,1,1), (2,1,2), (4,1,2), (2,1,3), (2,2,0), (4,2,0),
  (2,2,1), (2,3,0), (4,3,0)}` (so `t ∈ {2, 4, 8}` and `G ∈ {1, 2, 4, 8}`, covering every branch of the decoders:
  `s = 0, 1, 2, 3`, `a = 1, 2, 3`): builds both preprocessing circuits (checking every stored bit against its form
  `F_j(u)` on all `2^t` inputs, and `G_P,j`), the query circuit (checking `q_1`, `q_2` on every index and every coin
  string, and `G_Q`), and the reconstruction circuit (checking `G_R`); simulates the whole protocol (structures
  block by block, queries, reads at `g·2^(t−1) + q_j[g]`, answers, reconstruction) on every index and every coin
  string for 7 or more databases and asserts the output is `x_i`; checks, from the query circuit's own outputs,
  that for every index the `q_2` strings run over all `2^((t−1)G)` values exactly once as the coin string does
  (so both servers' queries are uniform); and runs the single-gate scan on all four circuits.
* `listed_count_check()` — at the real block width `w = 32768`, builds the query and both preprocessing circuits of
  every listed PF point, and the reconstruction circuits of `pf4g3` and `pf8g2`, and asserts their sizes equal the
  closed forms (the reconstruction circuit of `sd20`, with `3·(2^20 − 1)` gates, is the same construction as at
  small parameters and is skipped here only to stay within the sandbox's memory limit).

The `small_case_test` initial run executes all three (about 5 s, 330 MB). The `size` run prints the native points
and the nominations.

## 7. Native points and nominated direct sums (`n = 10^16`)

All native points have `n0 = 2^20` and are served by copies (rules §5.2), or combined in nominated direct sums
(rules §5.3):

| id | family, params | `S_1 = S_2` | `R` | `G_P,1` / `G_P,2` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `sd20` | SD, `k = 20` | 524,288 | 16 | 0 / 0 | 0 | 524,288 | 0 | 3,145,725 |
| `pf4g3` | PF, `a = 2` (`t = 4`), `s = 3` | 2,097,152 | 8 | 2,097,152 / 1,835,008 | 24 | 262,144 | 63 | 1,048,573 |
| `pf8g2` | PF, `a = 3` (`t = 8`), `s = 2` | 16,777,216 | 4 | 24,117,248 / 23,986,176 | 28 | 131,072 | 71 | 524,285 |

(`B_j = R_j`, `U_j = C_a,j`, `G_A,j = 0` throughout.)

Nominated direct sums at `n = 10^16` (`X = sd20`, `Y = pf4g3`; `a + b = ⌈n / 2^20⌉ = 9,536,743,165`, `b` the largest
value keeping `S` within the storage budget `σn`):

| budget | `a` (copies of `sd20`) | `b` (copies of `pf4g3`) | `W` | `S` |
|---|---:|---:|---:|---:|
| `σ = 1` | 6,357,828,778 | 3,178,914,387 | 4,166,666,667,425,792 | 9,999,999,998,885,888 |
| `σ = 1.1` | 5,722,045,900 | 3,814,697,265 | 4,000,000,000,655,360 | 10,999,999,999,508,480 |
| `σ = 2` | 2 | 9,536,743,163 | 2,500,000,000,770,048 | 19,999,999,998,820,352 |

Both parts are perfect, so every sum is valid (rules §5.3). **Headline candidate** (claims 1–5, the protected
`depir_point` check): the `σ = 2` direct sum, with

    W = 2,500,000,000,770,048,  S = 19,999,999,998,820,352,  C = 2,500,000,000,770,072,
    L = 10,000,000,005,177,469,  P = 39,999,999,996,592,128.

For reference, the copies candidates at `n = 10^16` are (in units of `n`, rounded): `sd20` `(W, S, C, L, P) ≈
(0.5, 0.5, 0.5, 3, 0.5)`, `pf4g3` `≈ (0.25, 2.0, 0.25, 1, 4)`, `pf8g2`
`≈ (0.125, 16, 0.125, 0.5, 39)`; the `σ = 1` sum `≈ (0.4167, 1.0, 0.4167, 2.33, 1.67)`.

Why these: at `S ≤ n` the split download alone gives `W = n/2`; mixing in the `t = 4` cube (`W/n0 = 1/4` at
`S/n0 = 2`) lowers `W` to `5n/12` within `S ≤ n`. At `S ≤ 2n` the `t = 4` cube alone fits only up to the rounding
of `n/2^20` copies (pure copies give `S = 2·2^20·⌈n/2^20⌉ > 2n`), so two copies of `sd20` absorb the rounding.

## 8. Relation to published work

* **Split download** is the trivial PIR (download everything), here with the database split between the two
  servers so that `S = n/2` meets the floor `S_1 + S_2 ≥ n` of rules §4.3.
* **Beimel–Ishai–Malkin** (CRYPTO 2000, *Reducing the servers' computation in private information retrieval:
  PIR with preprocessing*) introduced servers that store precomputed XORs of subsets of database blocks so that
  each server reads few words per query; PF is a scheme of this kind, specialised to one read per group of `t` rows.
* **PF** is also the degree-1 case of the polynomial / finite-difference schemes (Chor–Goldreich–Kushilevitz–Sudan's cube
  schemes; Henzinger–Ragavan's construction with `D = 1`, `r = 0`, where each server reads the single point `z` or
  `z ⊕ e_d` of the truth table of a linear function), in a forwarding form: the server reads one block per group and
  forwards it, with no server gates. **What is new:** the even/odd split of the truth table between the two servers
  — the client's mask `z` is restricted to even-weight vectors (for server 1) so that `z ⊕ e_d` is uniform over the
  odd-weight vectors (for server 2) — halves each server's storage relative to storing the full truth table, from
  `2^t/t` to `2^(t−1)/t` per database bit, and the explicit circuits, layout and exact counts in this cost model.
* No accepted prior result is cited.
