# Two-server covering-code cube PIR (CGKS, d = 3) with exact concrete costs

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is the classical two-server
> information-theoretic PIR of Chor, Goldreich, Kushilevitz and Sudan with a 3-dimensional cube and the covering
> code `{000, 111}`: communication `2·(N1 + N2 + N3) ≈ 6·n^(1/3)` bits per server, no preprocessing (each server
> stores the database as it is), and `≈ 4n` server gates. Every cost below is exact for the circuits described;
> correctness and privacy are perfect. One side of the cube may be `9·2^e` instead of a power of two, so the cube
> fits `n = 10^16` with only 1.33% slack. `costs.py` evaluates the theorem and lists one native point (used with the
> pad conversion); its small-case test builds every circuit gate by gate and simulates the whole protocol.

Notation. `w = 32768` (one block). `[N] = {0, …, N−1}`. Bits are numbered from the least significant (bit 0).
`⊕` is XOR, `∧` is AND. For a set `T ⊆ [N]` we identify `T` with its indicator vector `(T[0], …, T[N−1])`, and
`T △ {i}` is `T` with bit `i` flipped. All gates are 2-input gates of cost 1 (rules §3); a gate may read a wire
negated, the negation being part of its truth table (no separate NOT gate is ever used).

## 0. The theorem

**Theorem.** Let `c ∈ {1, 9}` and let `e1, e2, e3 ≥ 2` be integers with `e1 + e2 + e3 ≥ 15`. Put
`N1 = c·2^(e1)`, `N2 = 2^(e2)`, `N3 = 2^(e3)`, `n0 = N1·N2·N3` and `m = N1 + N2 + N3`. There is a two-server PIR scheme for databases of `n0` bits with perfect correctness and perfect
privacy whose circuits have, for each server `j ∈ {1, 2}` (both servers are identical),

| Quantity | Value |
|---|---|
| `S_j` | `n0` |
| `R_j`, `B_j` | `n0 / w` |
| `U_j` | `n0` |
| `G_A,j` | `4·n0 + 4·N1·N2 − m` |
| `G_P,j` | `0` |
| `C_q,j`, `C_a,j` | `m`, `m` |

and, for the client,

    G_Q = DecTop(c, e1) + Dec(e2) + Dec(e3) + m,
    G_R = 3·m − 1,

where `Dec(0) = Dec(1) = 0`, `Dec(κ) = 2^κ + Dec(⌈κ/2⌉) + Dec(⌊κ/2⌋)` for `κ ≥ 2`, `DecTop(1, e) = Dec(e)` and
`DecTop(9, e) = Dec(e) + 13 + 9·2^e`. Hence

    W = n0 + 4·n0 + 4·N1·N2 − m,   S = n0,   C = 2·m,   L = DecTop(c, e1) + Dec(e2) + Dec(e3) + 4·m − 1,   P = n0,

with error bounds `ε_c = ε_p = 0`, declared `kc = kp = "perfect"`.

(`n0 / w` is an integer because `n0 = c·2^(e1+e2+e3)` and `e1 + e2 + e3 ≥ 15`.)

## 1. The scheme

**Cube coordinates.** The index `i ∈ [n0]` arrives on `ℓ = ⌈log₂ n0⌉` wires: `ℓ = e1 + e2 + e3` for `c = 1`
and `ℓ = e1 + e2 + e3 + 4` for `c = 9` (since `8 < 9 < 16`). Write `i = i3 + N3·(i2 + N2·i1)` with `i3 ∈ [N3]`
(bits `0 .. e3−1`), `i2 ∈ [N2]` (the next `e2` bits) and `i1` = the remaining top `ℓ − e2 − e3` bits; all three
are wiring. Because `i < n0 = N1·N2·N3`, `i1 < N1`: for `c = 9`, `i1` is an `(e1 + 4)`-bit number in `[9·2^(e1)]`,
so its top 4 bits form a number in `[9]`. Cell `(j1, j2, j3)` of the cube is database bit
`x[j3 + N3·(j2 + N2·j1)]`, written `x[j1, j2, j3]`.

**Stored structure (both servers identical).** `DS_j = x`, bit `p` at position `p`. `S_j = n0` (a whole number of
blocks), no preprocessing gates (`G_P,j = 0`; storing costs `n0`, so `P = n0`).

**Query.** The client draws `m` uniform coins forming three sets `T1 ⊆ [N1]`, `T2 ⊆ [N2]`, `T3 ⊆ [N3]`, and sends

    q_1 = (T1, T2, T3),        q_2 = (T1 △ {i1}, T2 △ {i2}, T3 △ {i3}),

each as `m = N1 + N2 + N3` bits (the three indicator vectors in that order). It keeps as its state the three decoder
outputs `dec_k[j] = [i_k = j]` (`k = 1, 2, 3`, `j ∈ [N_k]`) computed by its query circuit.

**Answer.** Server `j` receives a query `(U1, U2, U3)` (its three indicator vectors), reads all `n0 / w` blocks of
`DS_j` (read node `β` at constant address `β`, `β ∈ [n0/w]`), and computes and sends `m` bits:

    z1[j1] = ⊕_{j2 ∈ U2, j3 ∈ U3} x[j1, j2, j3]     (j1 ∈ [N1]),
    z2[j2] = ⊕_{j1 ∈ U1, j3 ∈ U3} x[j1, j2, j3]     (j2 ∈ [N2]),
    z3[j3] = ⊕_{j1 ∈ U1, j2 ∈ U2} x[j1, j2, j3]     (j3 ∈ [N3]),

by the circuit of §4.1. Write `(z1, z2, z3)` for server 1's answer and `(z1', z2', z3')` for server 2's.

**Reconstruction.** The client outputs

    x̂ = ⊕_{k = 1, 2, 3} ( z_k[i_k] ⊕ z_k'[i_k] ),

computing each term as `⊕_{j ∈ [N_k]} dec_k[j] ∧ (z_k[j] ⊕ z_k'[j])` (§4.3).

## 2. Correctness

Fix `x`, `i` and the coins. Put `U_k^0 = T_k` and `U_k^1 = T_k △ {i_k}`, and for `σ ∈ {0,1}^3` let

    A_σ = ⊕_{j1 ∈ U_1^{σ1}, j2 ∈ U_2^{σ2}, j3 ∈ U_3^{σ3}} x[j1, j2, j3].

**Lemma 1.** `⊕_{σ ∈ {0,1}^3} A_σ = x_i`.

*Proof.* Cell `(j1, j2, j3)` is counted in `⊕_σ A_σ` with multiplicity
`Π_k ([j_k ∈ U_k^0] + [j_k ∈ U_k^1])`, and mod 2 the factor `[j_k ∈ T_k] ⊕ [j_k ∈ T_k △ {i_k}]` equals
`[j_k = i_k]`. So only the cell `(i1, i2, i3)` survives, once. ∎

**Lemma 2.** For each `k` and each `σ` with `σ_k = 0`, `A_σ ⊕ A_{σ ⊕ e_k}` is the XOR of `x` over the slice
`j_k = i_k`, the other two coordinates ranging over `U^{σ}` of their own coordinate. In particular
`A_000 ⊕ A_{e_k} = z_k[i_k]` (server 1's query is `U^0` in every coordinate) and `A_{111 ⊕ e_k} ⊕ A_111 = z_k'[i_k]`
(server 2's query is `U^1` in every coordinate).

*Proof.* `U_k^0` and `U_k^1` differ exactly in the element `i_k`, so the two box sums differ exactly by the slice
`j_k = i_k` of the box. For `σ = 000` the other coordinates range over `T`, which is server 1's `z_k[i_k]`; for
`σ = 111 ⊕ e_k` they range over `T △ {i}`, which is server 2's `z_k'[i_k]`. ∎

Hence `⊕_k (z_k[i_k] ⊕ z_k'[i_k]) = ⊕_k (A_000 ⊕ A_{e_k}) ⊕ ⊕_k (A_{111⊕e_k} ⊕ A_111) = 3·A_000 ⊕ 3·A_111 ⊕
⊕_{σ ∉ {000, 111}} A_σ = ⊕_σ A_σ = x_i` (mod 2, `3·A = A`). The reconstruction circuit computes exactly this
XOR (§4.3), so the output is `x_i` for every database, index and coin string: correctness is perfect.

## 3. Privacy

Servers use no coins; a server's view is its structure and its query (reads and answer are deterministic functions
of them). `q_1 = (T1, T2, T3)` is uniform on `{0,1}^m`. `q_2 = q_1 ⊕ v(i)` where `v(i)` is the fixed vector with
ones at the positions of `i1`, `i2`, `i3`, so `q_2` is uniform on `{0,1}^m` for every index. Each server's view
therefore has the same distribution for every two indices and every database: privacy is perfect.

## 4. Circuits and exact gate counts

The builder (`Circuit.gate` in `costs.py`: the folding rules of the challenge's reference builder, plus absorption
of negated inputs) folds constant inputs, single-argument tables, `f(x, x)` and `f(x, ¬x)`, merges identical gates,
and absorbs a negated input into the consuming gate's table. Counts are the gates feeding an output.

### 4.1 Answer: `G_A,j = 4·n0 + 4·N1·N2 − m`, `R_j = B_j = n0/w`, `U_j = n0`

The `n0 / w` read nodes at the constant addresses `0, …, n0/w − 1` are distinct blocks: `R_j = B_j = n0/w`. Their
outputs are the `n0` database bits; every one of them feeds a gate below, so `U_j = n0`. With the received query
`(U1, U2, U3)`:

1. `y[j1, j2] = ⊕_{j3} (U3[j3] ∧ x[j1, j2, j3])` for every `(j1, j2)`: `N3` ANDs and a chain of `N3 − 1` XORs (in
   increasing `j3`): `N1·N2·(2·N3 − 1)` gates.
2. `z1[j1] = ⊕_{j2} (U2[j2] ∧ y[j1, j2])`: `N1·(2·N2 − 1)` gates.
3. `z2[j2] = ⊕_{j1} (U1[j1] ∧ y[j1, j2])`: `N2·(2·N1 − 1)` gates.
4. `M[j1, j2] = U1[j1] ∧ U2[j2]`: `N1·N2` gates.
5. `z3[j3] = ⊕_{(j1, j2)} (M[j1, j2] ∧ x[j1, j2, j3])` (chain in row-major `(j1, j2)` order): `N3·(2·N1·N2 − 1)` gates.

Steps 2 and 3 compute the definitions of §1 because `⊕_{j2 ∈ U2} ⊕_{j3 ∈ U3} x = ⊕_{j2} U2[j2] ∧ y[j1, j2]` (and
symmetrically); step 5 because `[j1 ∈ U1 ∧ j2 ∈ U2] = M[j1, j2]`. Sum:

    N1N2(2N3 − 1) + N1(2N2 − 1) + N2(2N1 − 1) + N1N2 + N3(2N1N2 − 1) = 4·n0 + 4·N1·N2 − N1 − N2 − N3.

No gate has a constant input; the inputs of every gate are two distinct wires that are neither equal nor
complementary; and no two gates have the same function and inputs (the ANDs of step 1 and step 5 read different
cells or different masks; the AND `U2[j2] ∧ y[j1, j2]` and `U1[j1] ∧ y[j1, j2]` read different masks; each XOR chain
accumulates its own terms). So nothing folds or merges, and every gate feeds an output (each chain ends in an
answer bit, `y` feeds steps 2 and 3, `M` feeds step 5). The count is exact.

### 4.2 Query: `G_Q = DecTop(c, e1) + Dec(e2) + Dec(e3) + m`

* `q_1 = (T1, T2, T3)`: wiring.
* *Decoders for `i2`, `i3`, and for `i1` when `c = 1`.* `build_decoder` on the `e_k` bits of `i_k` returns the
  `N_k` lines `dec_k[j] = [i_k = j]`:
  for `e = 1` the lines are the literals `¬b_0, b_0` (no gate; they are only used inside the ANDs of the parent
  level, which read them negated or not in their tables); for `e ≥ 2` it decodes the low `h = ⌈e/2⌉` bits and the
  high `⌊e/2⌋` bits recursively and ANDs every pair, line `v` being `low[v mod 2^h] ∧ high[v >> h]`. For `e ≥ 2`
  every line is an AND gate that depends on all `e` bits, and the `2^e` lines are distinct functions, so nothing
  folds or merges: `Dec(e)` gates, with the recursion of §0. Since `e_k ≥ 2`, every state line `dec_k[j]` is a gate
  output (no negated literal is ever an output).
* *Decoder for `i1` when `c = 9`* (`build_top_decoder`, `build_dec9`). Split `i1 = lo + 2^(e1)·hi` with `lo` the
  low `e1` bits (any value in `[2^(e1)]`) and `hi = (b0, b1, b2, b3)` the top 4 bits, a number in `[9]`; every
  pair `(lo, hi) ∈ [2^(e1)] × [9]` occurs (it is `i1 = lo + 2^(e1)·hi < 9·2^(e1)`), so the domain is a product.
  - `lo` lines: `build_decoder` on the `e1 ≥ 2` low bits, `Dec(e1)` gates (as above).
  - `hi` lines `[hi = j]`, `j ∈ [9]`, 13 gates: let `d3` be `build_decoder` of `(b0, b1, b2)` (`Dec(3) = 12`
    gates, lines `[hi mod 8 = j]`). On `[9]`, `b3 = 1` only for `hi = 8`, and `hi mod 8 = j ≥ 1` only for
    `hi = j`. So `[hi = j] = d3[j]` for `1 ≤ j ≤ 7`, `[hi = 0] = d3[0] ∧ ¬b3` (1 gate; `hi = 8` also has
    `hi mod 8 = 0`), and `[hi = 8] = b3` (a wire).
  - Lines `dec_1[j] = lo[j mod 2^(e1)] ∧ hi[⌊j / 2^(e1)⌋]` for `j ∈ [9·2^(e1)]`: `9·2^(e1)` AND gates. They are
    correct on the domain (both factors are the indicator of the respective component). They are distinct
    functions of distinct input pairs; every one is a gate (both inputs are non-constant and independent on the
    product domain, so no fold applies).

  Total `Dec(e1) + 13 + 9·2^(e1) = DecTop(9, e1)` gates. On the product domain each `hi` line and each `lo` line
  is non-constant, and no `hi` line equals another wire or its negation (`d3[0]` differs from `[hi = 0]` at
  `hi = 8`; `d3[j]` for `j ≥ 1` is the only line that is 1 exactly at `hi = j`). The single-gate scan of §6 and the
  challenge's `odc_scan.scan_circuit_odc` (restricted and full modes, all `i ∈ [n0]`, all coins) at
  `(c, e1, e2, e3) = (9, 2, 2, 2)` find no removable gate.
* *Masking.* `q_2` bit `(k, j)` is `T_k[j] ⊕ dec_k[j]`: `m` gates.

All gates feed an output (a `q_2` bit or a state line); no merges (distinct functions). Exact.

### 4.3 Reconstruction: `G_R = 3·m − 1`

Inputs: the state lines `dec_k[j]` and the two answers. For each `k`:

* `v_k[j] = z_k[j] ⊕ z_k'[j]`: `N_k` gates;
* `s_k = ⊕_{j ∈ [N_k]} (dec_k[j] ∧ v_k[j])`, `N_k` ANDs and a chain of `N_k − 1` XORs; since exactly one line
  `dec_k[i_k]` is 1, `s_k = v_k[i_k] = z_k[i_k] ⊕ z_k'[i_k]`.

Output `(s_1 ⊕ s_2) ⊕ s_3`: 2 gates. Total `Σ_k (3·N_k − 1) + 2 = 3·m − 1`. All inputs of all gates are distinct
non-complementary wires, and no two gates share function and inputs: exact.

### 4.4 The scored costs

`W = w·R_j + G_A,j = n0 + 4·n0 + 4·N1·N2 − m` (both servers equal), `S = n0`, `C = C_q + C_a = 2·m`,
`L = G_Q + G_R`, `P = S_j + G_P,j = n0`.

## 5. No padding (rules §5)

1. **Stored bits.** Every stored bit is read on every execution (all blocks are read) and feeds an AND gate of
   step 1 and one of step 5. No alignment gaps (`n0` is a multiple of `w`).
2. **Message bits.** Every query bit is a coin (or a coin XOR a decoder line), independent uniform, so no query bit
   equals another on every execution; every query bit feeds AND gates (masks) of the answer circuit. Every answer
   bit `z_k[j]` is used by the reconstruction (through `v_k[j]`, selected when `i_k = j`). No answer bit equals
   another on every execution: `z1[j1]`, `z2[j2]`, `z3[j3]` are XORs over different, non-empty-for-some-query sets
   of cells, so for a suitable database and query they differ.
3. **Gates and reads.** *Reads:* every read output feeds gates. *Answer gates:* for every AND `U[·] ∧ (data)` the
   mask is a uniform coin bit independent of the data operand, and the data operand (`x`, `y` or the cell) takes
   both values for suitable databases, so all four input combinations occur; the gate's value enters an answer bit
   through an XOR chain (linearly), so replacing it by `0, 1, a, ¬a, b` or `¬b` changes that answer bit on some
   execution. The same holds for `M = U1 ∧ U2` (two independent coins) and for the XOR chain gates. *Query gates:*
   the index ranges over all of `[n0]`, so each of `i2`, `i3` ranges over all of its values, and `i1` over
   `[N1]`, whose `(lo, hi)` split is the product domain of §4.2; hence each decoder AND sees all four input
   combinations, and each masking XOR has an independent coin as one input. *Reconstruction gates:* `dec_k[j] ∧ v_k[j]` takes all four combinations
   (`v_k[j]` is a difference of answer bits that is 0 or 1 depending on the database), and the final output depends
   linearly on every `v_k[j]`, `s_k` and chain gate on the executions with `i_k = j`. Mechanically,
   `costs.single_gate_scan` tries every replacement `{0, 1, a, ¬a, b, ¬b}` of every gate of every built circuit (§6)
   and finds no removable gate.
4. **Static duplicate reads:** none; the read nodes have distinct constant addresses.
5. **Error-only subcircuits:** none; both errors are zero.

## 6. Cost script and small-case test (`costs.py`)

`costs.py` (standard library, exact integers) evaluates exactly the expressions of §0 (`cube_point`, `cube_GA`,
`cube_GQ`, `cube_GR`, `Dec`, `DecTop`) and nothing else. The counts are closed forms; in addition
`cube_small_test()` builds every circuit of §4 with the gate builder at `(c, e1, e2, e3) ∈ {(1,2,2,2), (1,2,2,3),
(1,2,3,2), (1,3,2,2), (9,2,2,2)}` (`n0 = 64`, `128` or `576`). The decoder branches `e = 2` and `e = 3` recurse
into the `e = 1` literal case, as do the decoders of `e = 14` and `e = 18` used at the listed point. The case
`c = 9` exercises `build_top_decoder` and `build_dec9`, which do not depend on `e1` beyond the low decoder. For
each case the test does the following:

1. **Answer circuit:** asserts its size is `G_A`; evaluates `z1, z2, z3` on 512 queries (including all-zeros and
   all-ones) for 9 databases (5 pseudo-random, all-ones, 3 unit databases) and compares with the definitions of §1
   computed directly; runs the single-gate scan.
2. **Query circuit:** asserts its size is `G_Q`; on every index and every coin string checks `q_1 = T`,
   `q_2 = T ⊕ v(i)` and the state lines (all `2^12` strings at `m = 12`; 128 strings, including all-zeros and
   all-ones, otherwise). For `m = 12` it also checks that the circuit's `q_2` runs over all `2^m` strings exactly
   once for every index. Runs the single-gate scan.
3. **Reconstruction and the whole protocol:** asserts the size is `G_R`. For every index, a sample of the coin
   strings (24 at `n0 = 64`, fewer for larger `n0`) and the 9 databases, it takes the queries from the query
   circuit and the answers from the definitions (shown equal to the answer circuit in step 1), and checks that the
   reconstruction circuit outputs `x_i`. Runs the single-gate scan.

The `small_case_test` initial run takes about 30 s and peaks at about 125 MB. The `size` run prints the native point.

## 7. Native point (`n = 10^16`)

`cube9x14_18_18`: `c = 9`, `(e1, e2, e3) = (14, 18, 18)`. That gives `N1 = 9·2^14 = 147,456`,
`N2 = N3 = 2^18 = 262,144`, `m = 671,744` and `n0 = 9·2^50 = 10,133,099,161,583,616` (= 1.0133·10^16).

| quantity | value |
|---|---:|
| `S_j = U_j` | 10,133,099,161,583,616 |
| `R_j = B_j` | 309,237,645,312 |
| `G_A,j` | 40,532,551,264,485,376 |
| `G_P,j` | 0 |
| `C_q,j = C_a,j` | 671,744 |
| `G_Q` | 1,362,549 (`DecTop(9, 14) = 16,712 + 13 + 147,456 = 164,181`; `Dec(18) = 263,312`) |
| `G_R` | 2,015,231 |

Candidate at `n = 10^16`: this point with the pad conversion. The scores were checked with the challenge's
`checkers/depir_point.py`:

| W | S | C | L | P |
|---:|---:|---:|---:|---:|
| 50,665,650,426,068,992 | 10,133,099,161,583,616 | 1,343,488 | 3,377,780 | 10,133,099,161,583,616 |

**Why this choice of sides.** Two sides are `2^18` and the third is `9·2^14 = 147,456`, just above
`10^16 / 2^36 ≈ 145,519.2`. Powers of two alone would need `2^54 = 1.8·10^16` (communication `6·2^18`). Only the
top coordinate can be a non-power of two without any division circuit, because it is just the high bits of the
index.

## 8. Relation to published work

* **Source.** Chor, Goldreich, Kushilevitz, Sudan, *Private Information Retrieval* (FOCS 1995; J. ACM 1998). That
  paper gives the `d`-dimensional cube scheme for `2^d` servers. It emulates that scheme with two servers through
  the covering code `{000, 111}` of `{0,1}^3`: each server answers for itself and its three Hamming neighbours.
  This gives `O(n^{1/3})` communication with two servers.
* **What is new here.** The explicit circuits, layout and exact gate counts in this cost model. Three routine
  simplifications:
  - The servers' own box sums cancel in the reconstruction: each appears four times among the eight emulated
    answers (Lemma 2). So each server sends only the `m` slice sums `z_k`, with no own bit.
  - The client reuses its query decoders as the selection lines of the reconstruction.
  - A `9·2^e` top side decoded with 13 extra gates.
* No accepted prior result is cited.
