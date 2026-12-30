# Parity-split forwarding cube with t = 5 and t = 6 rows per group: W = 0.1875 n within S ≤ 4n

> Written against `rules.md` revision 6.4, sections 2 to 8. This extends the parity-split forwarding cube (PF) of
> the earlier low-storage submission from `t = 2^a` rows per group to `t ∈ {5, 6}`.
>
> - **How it works.** Each server stores, for every group of `t` rows, the XORs of the even-weight (server 1) or
>   odd-weight (server 2) subsets of the group's rows. It reads one block per group at an address given by its
>   query and forwards it, with no server gates. `S = (2^(t−1)/t)·n0` and `W = n0/t`.
> - **Why `t = 5, 6` needs no division.** The row index `d ∈ [t]` is the top 3 bits of the index. The only new
>   circuit is a 5- or 6-gate row decoder on the restricted domain `[t]`.
> - **The new point.** `t = 5` gives `W = n/5` at `S = 3.2n`, and `t = 6` gives `W = n/6` at `S = 5.33n`. Their
>   nominated direct sum fits the storage budget `S ≤ 4n` with `W = 0.1875·n`. That is 25% below the `t = 4` point
>   `W = n/4`, the best `W` within `4n` of the earlier family. The finite-difference points all have
>   `S ≥ 10.27n`, so they do not compete there.
> - **Exactness and tests.** Every cost is exact; correctness and privacy are perfect. `costs.py` evaluates the
>   theorem and lists 2 native points and 1 nominated direct sum at `n = 10^16`. Its small-case test builds every
>   circuit gate by gate and simulates the whole protocol.

Notation. `w = 32768 = 2^15` (one block), `ω = 15`. `[N] = {0, …, N−1}`. Bits are numbered from the least
significant (bit 0). `par(u)` is the parity of the number of 1 bits of the integer `u`. `e_p` is the integer `2^p`.
`⊕` is XOR (bitwise on blocks). All gates are 2-input gates of cost 1 (rules §3); a gate may read a wire negated,
the negation being part of its truth table (no separate NOT gate is ever used).

## 0. The theorem

**Theorem.** Let `w = 32768`. For every `t ∈ {5, 6}` and every integer `s ≥ 0`, put `G = 2^s`. There is a two-server
PIR scheme for `n0 = t·G·w` bits with perfect correctness and perfect privacy whose circuits have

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

    G_Q = Dec(s) + DecR(t) + [s ≥ 1]·(t − 1)·G + (t − 1)·G,
    G_R = G·w + 3·(G·w − 1),

where `Dec(0) = Dec(1) = 0`, `Dec(κ) = 2^κ + Dec(⌈κ/2⌉) + Dec(⌊κ/2⌋)` for `κ ≥ 2`, `DecR(5) = 5` and `DecR(6) = 6`.
Hence `W = w·G = n0/t`, `S = 2^(t−1)·G·w`, `C = (t − 1)·G + G·w`, `L = G_Q + G_R` and
`P = 2^(t−1)·G·w + G·w·(2^(t−1) − t + 2^(t−2))`, with `ε_c = ε_p = 0` (perfect).

## 1. The scheme

**Index and rows.** `i ∈ [n0]`, `n0 = t·G·w = t·2^(ω + s)`, arrives on `ℓ = ⌈log₂ n0⌉ = ω + s + 3` wires
(`4 < t < 8`). Write `i = c + w·g + w·G·d` with `c ∈ [w]` (bits `0 .. ω−1`), `g ∈ [G]` (bits `ω .. ω+s−1`) and `d`
the top 3 bits (bits `ω+s .. ω+s+2`); all three are wiring, and `d ∈ [t]` because `i < t·2^(ω+s)`. Row `(g, d)`
is the `w`-bit string `X_{g,d} = x[w·(g + G·d) .. w·(g + G·d) + w)`,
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

**PF.** `q_1` is the uniform coin string. `q_2 = q_1 ⊕ λ(i)` where `λ(i)` is a fixed vector for each index, so
`q_2` is uniform on `{0,1}^{(t−1)G}` for every index. For every database and every two indices each server's view
has the same distribution: privacy is perfect (statistical distance 0). Both bounds are exactly zero, so both are
declared `"perfect"` (rules §7).

## 4. Circuits and exact gate counts

The builder (`Circuit.gate` in `costs.py`, the folding rules of the challenge's reference builder, plus absorption of negated inputs) folds constant
inputs, single-argument tables, `f(x, x)` and `f(x, ¬x)`, merges identical gates, and absorbs a negated input into
the consuming gate's truth table (so a negation never costs a gate when it is consumed by a gate; no circuit below
has a negated output). Counts are the gates feeding an output. Every count below is a closed form; `costs.py`
additionally builds every circuit and asserts equality with the closed form (§6).

### 4.1 Answer, preprocessing, query and reconstruction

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
   the wire `X_(t−1)`: `2^(t−2) − 1` gates.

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
* *Row lines `[d_i = p]`, `p < t − 1`* (`build_dec_rows`). `d = b0 + 2·b1 + 4·b2` lies in `[t]`.
  - `t = 5` (domain `0..4`; `b2 = 1` only for `d = 4`): `[d=0] = (¬b0 ∧ ¬b1) ∧ ¬b2`, `[d=1] = b0 ∧ ¬b1`,
    `[d=2] = ¬b0 ∧ b1`, `[d=3] = b0 ∧ b1`. On the domain `b0 = 1` or `b1 = 1` forces `b2 = 0`, so the last three
    lines are exact. `d = 4` also has `b0 = b1 = 0`, which is why `[d = 0]` needs `¬b2`. That is `DecR(5) = 5`
    gates.
  - `t = 6` (domain `0..5`; `b1 = b2 = 1` never occurs): with `n = ¬b1 ∧ ¬b2` (`d ∈ {0, 1}`), `[d=0] = n ∧ ¬b0`,
    `[d=1] = n ∧ b0`, `[d=2] = ¬b0 ∧ b1`, `[d=3] = b0 ∧ b1`, `[d=4] = ¬b0 ∧ b2`. On the domain `b1 = 1` forces
    `b2 = 0`, and `b2 = 1` forces `b1 = 0`. That is `DecR(6) = 6` gates.
  - In both cases every gate depends on two distinct input wires (negations are absorbed into its table).
    The lines are distinct functions on the domain, so nothing folds or merges, and every gate feeds a line.
    The single-gate scans of §6 (all valid indices, all coin strings) find no removable gate, in particular no
    gate that equals a constant, an input or its negation on the restricted domain.
* *Lines `λ_{g,p}`.* For `s ≥ 1`, `λ_{g,p} = [g_i = g] ∧ [d_i = p]`: one AND for each of the `(t−1)·G` pairs (a
  literal input is read negated inside the AND's table); for `s = 0`, `λ_{0,p} = [d_i = p]` is a wire.
* *Masking.* `q_2[g, p] = u_{g,p} ⊕ λ_{g,p}`: one gate each, `(t − 1)·G` .

The `λ_{g,p}` are distinct, non-constant, and no two gates share inputs and function, so nothing merges or folds:
`G_Q = Dec(s) + DecR(t) + [s ≥ 1]·(t−1)·G + (t−1)·G`.

**Reconstruction `G_R = G·w + 3·(G·w − 1)`.** `Y_{g,b} = A_g[b] ⊕ B_g[b]` for all `g`, `b`: `G·w` gates. Then a
complete binary multiplexer tree (a multiplexer `s ? b : a` is `a ⊕ (s ∧ (a ⊕ b))`, 3 gates) over the `G·w = 2^(ω+s)` leaves `Y`, leaf number `b + w·g`, with select
bits the low `ω + s` index bits (`c`, then `g`): `G·w − 1` multiplexers, 3 gates each, outputting
`Y_{g_i, c} = (A_{g_i} ⊕ B_{g_i})[c]`. No constant inputs, all input pairs distinct: exact.

### 4.2 The scored costs

`W = max_j (w·R_j + G_A,j) = w·G`; `S`, `C = C_q + C_a`, `L = G_Q + G_R` and `P = max_j (S_j + G_P,j)` (server 1) are
as stated in §0.

## 5. No padding (rules §5)

1. **Stored bits.** Block `g·2^(t−1) + u` is read whenever
   `q_j[g] = u`, which has probability `2^(1−t) > 0` for every index (the queries are uniform, §3), and then every
   bit of it is an answer output. This includes server 1's all-zero block at `u = 0` (the XOR of the empty row set,
   a value of the encoding like the all-zero blocks of the starter's truth tables), which is read with probability
   `2^(1−t)` and forwarded; the client's reconstruction XOR consumes it (§4.2). By the formal test of rules §5
   kind 1 (the test defining `U_j`), a stored bit is padding only if on every execution it is not read or its wire
   feeds no gate, read address or output; every bit of this block is read on the executions with `q_1[g] = 0` and
   then feeds an answer output, so it is used. It is not metadata or junk: it is the value `⊕_{p ∈ ∅} X_{g,p}` of
   the encoding at the point `σ = 0`, exactly as the starter's truth tables store the (constant zero) values
   `f(y)` at the points `|y| < D`. It is one block in `2^(t−1)` (16 for `t = 5`, 32 for `t = 6`) of server 1's structure. No alignment gaps
   exist (every `S_j` is a multiple of `w`).
2. **Message bits.** Every query bit
   is an address bit of a read node; every answer bit `A_g[b]` (or `B_g[b]`) is consumed by the XOR `Y_{g,b}`, which
   is the output for the indices with `(g_i, c_i) = (g, b)`. No query or answer bit equals another bit of the same
   message on every execution (the `u_{g,p}` are independent coins; distinct answer bits are bits of distinct
   stored blocks or positions and differ for some database).
3. **Gates and reads.** *Reads:* every read node's output feeds answer outputs. *Preprocessing:* each gate's value
   is a distinct linear form `Y ⊕ X_h` of the row bits that appears with coefficient 1 in the stored output computed
   from it, and replacing it by `0, 1, Y, ¬Y, X_h` or `¬X_h` changes that stored output for some database.
   *Query:* the index ranges over `[n0]`, so `g` takes all values in `[G]` (the decoder of `g` sees all its input
   combinations, as before) and `d` all values in `[t]`. Each row-line gate of §4.1 takes all four input
   combinations on that domain:
   - for `t = 5`: `(b0, b1)` takes all four values on `d ∈ 0..3`, and `(¬b0∧¬b1, b2)` takes `(1,0)` at `d = 0`,
     `(1,1)` at `d = 4` and `(0,0)` at `d = 1`, but never `(0,1)`. That gate is `[d = 0]`. Its replacements
     `0, 1, a, ¬a, b, ¬b` differ from it at `d = 4` (`a`), at `d = 0` (`0`, `b`, `¬a`), and at `d = 1` (`1`, `¬b`).
   - for `t = 6`: `n = ¬b1 ∧ ¬b2` sees `(b1, b2) ∈ {(0,0), (1,0), (0,1)}`, and each of the other gates sees all four
     combinations of its inputs on `d ∈ 0..5`, except where the domain forbids one; the mechanical scan (§6) covers
     every case.

   Replacing a line changes `q_2` (through the masking XOR with an independent coin) on some execution. Each
   masking XOR has an independent uniform coin as one input. *Reconstruction:* along the multiplexer path to the output for an
   index with `(g_i, c_i) = (g, b)`, the output equals `Y_{g,b}`; the pair `(A_g[b], B_g[b])` takes the values
   `(0,0)` (zero database), `(0,1)` (`u_g = 0` for server 1, `x_i = 1`), `(1,0)` and `(1,1)` (a database whose only
   1 is bit `b` of row `(g, 0)`, `u_g = e_0`, so `A_g[b] = 1`, with `d_i = 0`, resp. `d_i ≠ 0`), so no replacement
   of a pairing XOR by `0, 1, a, ¬a, b, ¬b` preserves the output; multiplexer gates are irredundant because the
   leaves are independent database bits for a fixed index and coins. Mechanically, `costs.single_gate_scan` tries
   every replacement `{0, 1, a, ¬a, b, ¬b}` of every gate of every built circuit (both preprocessing circuits,
   query, reconstruction) in the small-case test, over all valid inputs (preprocessing: all `2^t` row values;
   query: all indices and all coin strings when there are at most 10 coins, 256 coin strings otherwise;
   reconstruction: the same executions for at least seven databases) and finds no removable gate.
4. **Static duplicate reads:** none; the read nodes of a server address disjoint ranges.
5. **Error-only subcircuits:** none; both errors are zero.

## 6. Cost script and small-case tests (`costs.py`)

`costs.py` (standard library, exact integers) evaluates exactly the expressions of §0 (`pf_point(t, s)` with `Dec`,
`DEC_R`, `pf_GP`, `pf_GQ`, `pf_GR`) and nothing else. In addition it builds every circuit of §4 with the gate
builder and checks the closed forms.

* `pf_small_test()` runs PF at `(w, t, s) ∈ {(2,5,0), (4,5,0), (2,6,0), (4,6,0), (2,5,1), (2,6,1), (4,5,1), (2,5,2),
  (2,6,2)}`, covering both `t` and the decoder of `g` for `s = 0, 1, 2`. For each case it:
  1. builds both preprocessing circuits, checks every stored bit against its form `F_j(u)` on all `2^t` inputs, and
     checks `G_P,j`;
  2. builds the query circuit and checks `q_1`, `q_2` and `G_Q` on every index, for every coin string when there
     are at most 10 coins and for 256 coin strings otherwise;
  3. builds the reconstruction circuit and checks `G_R`;
  4. simulates the whole protocol (structures block by block, queries, reads at `g·2^(t−1) + q_j[g]`, answers,
     reconstruction) on the same executions for at least 7 databases, and asserts the output is `x_i`;
  5. when all coin strings are enumerated, checks from the query circuit's own outputs that for every index the
     `q_2` strings run over all values exactly once (uniform queries);
  6. runs the single-gate scan on all four circuits.
* `listed_count_check()` builds, at the real block width `w = 32768`, the query circuit, both preprocessing
  circuits and the reconstruction circuit of both listed points, and asserts that their sizes equal the closed
  forms.

The `small_case_test` initial run takes about 11 s. The `size` run prints the native points and the nomination.

## 7. Native points and the nominated direct sum (`n = 10^16`)

| id | params | `n0` | `S_1 = S_2` | `R` | `G_P,1` / `G_P,2` | `C_q` | `C_a` | `G_Q` | `G_R` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `pf5g0` | `t = 5`, `s = 0` | 163,840 | 524,288 | 1 | 622,592 / 589,824 | 4 | 32,768 | 9 | 131,069 |
| `pf6g0` | `t = 6`, `s = 0` | 196,608 | 1,048,576 | 1 | 1,376,256 / 1,343,488 | 5 | 32,768 | 11 | 131,069 |

(`B_j = R_j`, `U_j = C_a,j`, `G_A,j = 0`.) Copies (rules §5.2) give, in units of `n`:
- `pf5g0`: `(W, S, C, L, P) = (0.2, 3.2, 0.2 + 4/n, 0.8 + 265/n, 7)`. `W`, `S` and `P` are exact multiples of
  `n`, since `n / 163,840` is an integer.
- `pf6g0`: `≈ (0.1667, 5.333, 0.1667, 0.6667, 12.33)`.

**Nominated direct sum (headline).** `X = pf5g0`, `a = 38,146,972,658` copies, and `Y = pf6g0`,
`b = 19,073,486,327` copies. Here `b` is the largest value such that, with the fewest copies of `X` covering
the rest of `n`, the storage is at most `4n`. The checker computes:

    W = 1,875,000,000,020,480,  S = 39,999,999,999,737,856,  C = 1,875,000,000,020,489,
    L = 7,500,000,000,082,454,  P = 89,999,999,999,279,104.

So `W = 0.1875·n` within `S ≤ 4n`. Compare `n/4` for the earlier family's best listed candidate within `4n` (copies
of a `t = 4` point), about `0.232·n` for its best possible two-part sum there (`t = 4` with `t = 8`), and `n/5` for
`t = 5` alone. Among the PF points, mixing `t = 5` and `t = 6` is the best two-part combination under
`S ≤ 4n`. Writing `f` for the share of `n` held by the second part:
- `t = 4` with `t = 6` gives `0.2·n` (`f = 0.6`);
- `t = 5` with `t = 7` gives `0.192·n` (`f = 0.135`).

## 8. Relation to published work and to earlier submissions

* **Earlier submission.** The construction (even/odd split of the group truth table between the servers,
  forwarding, layout, preprocessing, reconstruction) is that of the earlier low-storage submission's PF family
  (`t = 2^a`), credited here as the source of the construction (and declared as a dependency of this submission);
  everything used is re-proved in this document, and no prior result is cited. What is new here:
  - `t ∈ {5, 6}`, which needs the restricted-domain row decoders (§4.1) and the index split with `d` in the top
    3 bits;
  - the `σ = 4` direct sum.
* **Beimel–Ishai–Malkin** (CRYPTO 2000, *Reducing the servers' computation in private information retrieval: PIR
  with preprocessing*) introduced servers that store precomputed XORs of subsets of database blocks. PF is a
  scheme of this kind. It is also the degree-1, forwarding case of the polynomial / finite-difference schemes
  (Chor–Goldreich–Kushilevitz–Sudan; Henzinger–Ragavan).
* No accepted prior result is cited.
