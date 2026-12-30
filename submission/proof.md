# Two-server cube PIR with product subset-XOR tables (CGKS d = 3 + four-Russians tables), exact costs

> Written against `rules.md` revision 6.4, sections 2 to 8. The client side and the messages are exactly those of the
> classical two-server covering-code cube PIR of Chor, Goldreich, Kushilevitz and Sudan (sides `N1 × N2 × N3`,
> `m = N1 + N2 + N3` query bits and `m` answer bits per server). The servers precompute, for every answer family,
> the XOR of every masked sub-rectangle of small `γa × γb` tiles of the cube. The address of every read is then
> just a group of raw query bits, so the server's work drops from `≈ 5n` to `≈ 6n/(γa·γb)` at the price of
> storage `≈ 3n·2^(γa+γb)/(γa·γb)`. Correctness and privacy are perfect. `costs.py` evaluates the theorem and lists
> 8 native points at `n = 10^16` (pad conversion); its small-case test builds the preprocessing, answer, query and
> reconstruction circuits gate by gate, resolves every read, and simulates the whole protocol.

Notation. `w = 32768`. `[N] = {0, …, N−1}`. Bits are numbered from the least significant (bit 0). `⊕` is XOR, `∧` is
AND. For a set `T ⊆ [N]` we identify `T` with its indicator vector, and `T △ {i}` is `T` with bit `i` flipped. All
gates are 2-input gates of cost 1; a gate may read a wire negated, the negation being part of its truth table.
Coordinates of the cube are numbered `0, 1, 2` (for `j1, j2, j3`).

## 0. The theorem

**Parameters.** `c ∈ {1, 9}`, integers `e1, e2, e3 ≥ 2` with `N1 = c·2^(e1)`, `N2 = 2^(e2)`, `N3 = 2^(e3)` all
multiples of `w`, and tile widths `γa, γb ≥ 1`. Put `n0 = N1·N2·N3` and `m = N1 + N2 + N3`.

**Chunks.** `chunks(N, γ)` splits `[N]` into consecutive chunks of `γ` elements, the last one possibly shorter (sizes
`γ, …, γ, N mod γ`). For each `k ∈ {0, 1, 2}` let `(a_k, b_k)` be the other two coordinates in increasing order
(`(1,2)`, `(0,2)`, `(0,1)`), and let `P_k = chunks(N_{a_k}, γa)` and `Q_k = chunks(N_{b_k}, γb)`. The theorem
requires `|P_k| ≥ 3`, `|Q_k| ≥ 3` and `|P_k|` or `|Q_k|` even, for each `k`. Put `T_k = |P_k|·|Q_k|` (tiles of
table `k`), `E_k = (Σ_{A ∈ P_k} 2^|A|)·(Σ_{B ∈ Q_k} 2^|B|)`, `F_k = (Σ_{A ∈ P_k} (2^|A| − 1))·(Σ_{B ∈ Q_k} (2^|B| − 1))`
and `σ(Q) = Σ_{B ∈ Q} (2^|B| − 1 − |B|)`.

**Theorem.** There is a two-server PIR scheme for databases of `n0` bits with perfect correctness and perfect privacy
whose circuits have, for each server `j ∈ {1, 2}` (both servers are identical),

| Quantity | Value |
|---|---|
| `S_j` | `Σ_k N_k·E_k` |
| `R_j`, `B_j` | `Σ_k T_k·N_k / w` |
| `U_j` | `w·R_j` |
| `G_A,j` | `Σ_k N_k·(T_k − 1)` |
| `G_P,j` | `Σ_k N_k·F_k + N1·N2·σ(chunks(N3, γb)) + N1·N3·σ(chunks(N2, γb))` |
| `C_q,j`, `C_a,j` | `m`, `m` |

and, for the client (the same circuits as the plain cube scheme),

    G_Q = DecTop(c, e1) + Dec(e2) + Dec(e3) + m,        G_R = 3·m − 1,

where `Dec(0) = Dec(1) = 0`, `Dec(κ) = 2^κ + Dec(⌈κ/2⌉) + Dec(⌊κ/2⌋)` (`κ ≥ 2`), `DecTop(1, e) = Dec(e)` and
`DecTop(9, e) = Dec(e) + 13 + 9·2^e`. Hence `W = Σ_k N_k·(2·T_k − 1)`, `S = S_j`, `C = 2m`, `L = G_Q + G_R`,
`P = S_j + G_P,j`, with `ε_c = ε_p = 0` (`kc = kp = "perfect"`).

## 1. The scheme

**Cube coordinates and messages (as in the plain cube scheme).** The index `i ∈ [n0]` arrives on
`ℓ = ⌈log₂ n0⌉` wires (`e1 + e2 + e3`, plus 4 when `c = 9`). Write `i = i3 + N3·(i2 + N2·i1)`: `i3` is bits
`0 .. e3−1`, `i2` the next `e2` bits, and `i1` the remaining top bits (all wiring). Since `i < n0`, `i1 < N1`.
Cell `(j1, j2, j3)` is database bit `x[j3 + N3·(j2 + N2·j1)]`. The client draws uniform `T1 ⊆ [N1]`, `T2 ⊆ [N2]`,
`T3 ⊆ [N3]` (`m` coins), sends `q_1 = (T1, T2, T3)` and `q_2 = (T1 △ {i1}, T2 △ {i2}, T3 △ {i3})`, each `m` bits,
and keeps the decoder lines `dec_k[j] = [i_k = j]` as its state. A server that receives `(U1, U2, U3)` sends the
`m` bits

    z1[j1] = ⊕_{j2 ∈ U2, j3 ∈ U3} x[j1, j2, j3],  z2[j2] = ⊕_{j1 ∈ U1, j3 ∈ U3} x[j1, j2, j3],  z3[j3] = ⊕_{j1 ∈ U1, j2 ∈ U2} x[j1, j2, j3].

The client outputs `⊕_k (z_k[i_k] ⊕ z_k'[i_k])`.

**Tables.** For each `k` (rows `r ∈ [N_k]` = values of coordinate `k`), table `k` has one tile per pair
`(A, B) ∈ P_k × Q_k`, enumerated in row-major order (chunk index of `A` outer, of `B` inner). A tile has
`2^(|A|+|B|)` entries per row, indexed by `u = ua + 2^|A|·ub` with `ua ∈ [2^|A|]`, `ub ∈ [2^|B|]`. Bit `α` of `ua`
stands for the `a_k`-value `start(A) + α`, and bit `β` of `ub` for the `b_k`-value `start(B) + β`. Write
`cell_k(r, v_a, v_b)` for the cell whose coordinate `k` is `r`, coordinate `a_k` is `v_a` and coordinate `b_k`
is `v_b`.

*Offset cells.* Tiles come in pairs that share an offset cell.
- If `|P_k|` is even, tile `(A_p, B_q)` (chunk indices `p`, `q`) is paired with `(A_{p⊕1}, B_q)`. Their offset cell
  is `o = (start(A_{2⌊p/2⌋+2 mod |P_k|}), start(B_{q+1 mod |Q_k|}))`.
- Otherwise `|Q_k|` is even. Then `(A_p, B_q)` is paired with `(A_p, B_{q⊕1})`, and
  `o = (start(A_{p+1 mod |P_k|}), start(B_{2⌊q/2⌋+2 mod |Q_k|}))`.

In both cases (since `|P_k|, |Q_k| ≥ 3`) **the offset cell lies outside the tile in both coordinates**: its
`a_k`-value is not in `A` and its `b_k`-value is not in `B`.

*Why offsets.* The offsets cancel in every answer (Lemma 0), but they are a structural part of the construction.

- **No constant stored bits.** Without them, every entry with an empty mask part would be the constant 0.
- **An irredundant preprocessing circuit.** Without them, distinct entry gates would compute the same function,
  and the builder would merge them, so a table would have to store a copy of a gate's value computed elsewhere.
  - Tables 1 and 2 both cut coordinate 0 into chunks of `γa`. Their entries with `|ub| = 1` would both be
    `⊕_{j1 ∈ ua} x[j1, j2, j3]`.
  - When `γa = γb`, a table-0 entry with `|ub| = 1` would equal a table-2 row sum.

  The offset cell outside the tile in both coordinates is exactly what makes every gate a distinct function (§4.1,
  "No merges"). That invariant is what gives the exact closed form for `G_P,j`.

*Entries.*

    E_{k,t}[u][r] = x[cell_k(r, o_t)] ⊕ ⊕_{α ∈ ua, β ∈ ub} x[cell_k(r, start(A)+α, start(B)+β)].

*Layout.* `DS_j` = table 0 ‖ table 1 ‖ table 2. Table `k` consists of `N_k / w` row blocks `β`. Each row block
lists, for every tile `t` in order and every `u ∈ [2^(|A_t|+|B_t|)]`, one block (`w` bits) holding
`E_{k,t}[u][r]` for `r = β·w, …, β·w + w − 1`. So table `k` has `(N_k/w)·E_k` blocks, and the block of
`(k, β, t, u)` is

    base_k + β·E_k + off_t + u,    base_k = Σ_{k' < k} (N_{k'}/w)·E_{k'},  off_t = Σ_{t' < t} 2^(|A_{t'}|+|B_{t'}|).

There are no gaps: `S_j = Σ_k N_k·E_k`.

**Answer.** For every `(k, β, t)` the server has one read node. Its constant base is `base_k + β·E_k + off_t`, and
its offset is the `|A_t| + |B_t|` query wires `U_{a_k}[start(A_t)], …, U_{a_k}[start(A_t)+|A_t|−1]`,
`U_{b_k}[start(B_t)], …, U_{b_k}[start(B_t)+|B_t|−1]` (least significant first). This offset is exactly the number
`u_t = ua + 2^|A_t|·ub` with `ua = U_{a_k} ∩ A_t` and `ub = U_{b_k} ∩ B_t` in the bit convention above. No gate is
used, and the address lies in `[base_k + β·E_k + off_t, … + 2^(|A_t|+|B_t|))`, inside the table. The answer is

    z_k[r] = ⊕_{t} (bit r − β·w of read node (k, β, t)),  β = ⌊r / w⌋,

a chain of `T_k − 1` XORs per row.

## 2. Correctness

**Lemma 0 (tables).** For every `k`, `r` and query, `⊕_t E_{k,t}[u_t][r] = z_k[r]`.

*Proof.* By definition `E_{k,t}[u_t][r] = x[cell_k(r, o_t)] ⊕ ⊕_{(v_a, v_b) ∈ (U_{a_k} ∩ A_t) × (U_{b_k} ∩ B_t)}
x[cell_k(r, v_a, v_b)]`. The tiles partition `[N_{a_k}] × [N_{b_k}]`, so the second parts XOR to
`⊕_{v_a ∈ U_{a_k}, v_b ∈ U_{b_k}} x[cell_k(r, v_a, v_b)] = z_k[r]`. The offsets cancel because the tiles of a pair
share their offset cell and every tile is in exactly one pair. ∎

So each server's answer is exactly `(z1, z2, z3)` of its query, as in the plain cube scheme, and the rest of the
argument is that scheme's.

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
XOR (§4.4), so the output is `x_i` for every database, index and coin string: correctness is perfect.

## 3. Privacy

Servers use no coins; a server's view is its structure and its query (reads and answer are deterministic functions
of them). `q_1 = (T1, T2, T3)` is uniform on `{0,1}^m`. `q_2 = q_1 ⊕ v(i)` where `v(i)` is the fixed vector with
ones at the positions of `i1`, `i2`, `i3`, so `q_2` is uniform on `{0,1}^m` for every index. Each server's view
therefore has the same distribution for every two indices and every database: privacy is perfect.

## 4. Circuits and exact gate counts

The builder (`Circuit.gate` in `costs.py`: the folding rules of the challenge's reference builder, plus absorption
of negated inputs) folds constant inputs, single-argument tables, `f(x, x)` and `f(x, ¬x)`, merges identical gates,
and absorbs a negated input into the consuming gate's table. Counts are the gates feeding an output. In the
preprocessing and answer circuits every gate is an XOR whose two inputs are distinct non-complementary wires,
so nothing folds. §4.1 shows that no two gates compute the same function, so nothing merges either.

### 4.1 Preprocessing: `G_P,j = Σ_k N_k·F_k + N1·N2·σ(chunks(N3, γb)) + N1·N3·σ(chunks(N2, γb))`

The preprocessing circuit reads the database and outputs `DS_j`.

* **Row sums `Rs`.** For a pair of fixed coordinates, a chunk `B` of the remaining coordinate and a subset
  `ub ⊆ B` with `|ub| ≥ 2`, `Rs = ⊕_{β ∈ ub} x[…]` is computed as `Rs(ub minus its highest element) ⊕ x[highest]`,
  one gate per subset.
  - Tables 0 and 1 both chunk coordinate 2 by `γb`, and both need, for every `(j1, j2)` and every chunk `B` of
    coordinate 2, all these sums `⊕_{j3 ∈ ub} x[j1, j2, j3]`. They are built once and shared:
    `N1·N2·σ(chunks(N3, γb))` gates.
  - Table 2 chunks coordinate 1 by `γb`; for every `(j1, j3)` and chunk `B` of coordinate 1 it needs
    `⊕_{j2 ∈ ub} x[j1, j2, j3]`: `N1·N3·σ(chunks(N2, γb))` gates.
  - Singletons are wires.
* **Entries.** For every `k`, row `r` and tile `t = (A, B)`, with `c_t = x[cell_k(r, o_t)]`:
  - `E[ua][ub] = c_t` (a wire) when `ua = ∅` or `ub = ∅`;
  - otherwise `E[ua][ub] = E[ua minus its lowest element][ub] ⊕ Rs(r, start(A) + low(ua), B, ub)`, one gate per
    pair of non-empty `ua`, `ub`.

  This gives `(2^|A| − 1)·(2^|B| − 1)` gates per tile and row, and `N_k·F_k` gates for table `k`. By induction on
  `|ua|`, `E[ua][ub] = c_t ⊕ ⊕_{α ∈ ua, β ∈ ub} x[…]` as required.

**No merges.** Identify each gate with the set of cells its function XORs (every gate is a XOR of distinct
database bits, so its function is a non-empty set `Σ`). Gates merge only if their sets are equal.

* An `Rs` gate has `|Σ| ≥ 2`, two fixed coordinates, and the third inside one chunk.
* An `E` gate of table `k` has set `Σ = {o} ∪ ({r} × ua' × ub')`, in the coordinates `(k, a_k, b_k)`, with
  `ua' ⊆ A`, `ub' ⊆ B` non-empty. All its cells have coordinate `k` equal to `r`. Its offset cell `o` differs
  from every other cell of `Σ` in **both** coordinates `a_k` and `b_k`.

The cases:

1. *`E` vs `Rs`.* An `Rs` set has two constant coordinates. An `E` set has constant coordinate `k` but not
   `a_k` or `b_k`, because `o` differs from the other cells in both. So they are never equal.
2. *`E` of table `k` vs `E` of table `l ≠ k`.* Equality would make coordinate `l` constant on the `E_k` set.
   But `l ∈ {a_k, b_k}`, and `o` differs from the rest in coordinate `l`.
3. *`E` vs `E`, same table, different rows.* Different constant coordinate `k`.
4. *`E` vs `E`, same table and row, same tile.* The sets differ in `ua' × ub'`.
5. *`E` vs `E`, same table and row, different tiles `t1 ≠ t2`.* The non-offset parts lie in different tiles.
   - The sets could only be equal if each set's offset cell is the other's single non-offset cell. That needs
     `o_{t1} ∈ t2` and `o_{t2} ∈ t1`.
   - For pairing along `a` the offset moves `+1` chunk in `b`, so this needs `2 ≡ 0 (mod |Q_k|)`, impossible
     for `|Q_k| ≥ 3`.
   - For pairing along `b` it needs `2 ≡ 0 (mod |P_k|)`, also impossible.
   - Tiles of one pair share `o`, but their other parts lie in different tiles.
6. *`Rs` vs `Rs`.* Within one family the sets are distinct subsets. Across the two families, a set
   `{j1}×{j2}×ub` equals a set `{j1}×ub''×{j3}` only for singletons, which are wires, not gates.

So every gate is a distinct function, the builder merges nothing, and the count is exact. Every gate feeds a stored
entry (an `E` gate is itself an entry; an `Rs` gate feeds `E` gates). The test (§6) confirms the closed form on
the built circuits.

### 4.2 Answer: `G_A,j = Σ_k N_k·(T_k − 1)`, `R_j = B_j = Σ_k T_k·N_k/w`, `U_j = w·R_j`

* **Reads.** There is one read node per `(k, β, t)`: `R_j = Σ_k T_k·(N_k / w)`. The address ranges of different
  read nodes are disjoint, so on every execution all read nodes address distinct blocks: `B_j = R_j`. Every output
  bit of every read feeds an XOR of a chain (`T_k ≥ 9 > 1`), so `U_j = w·R_j`.
* **Gates.** For every row of every table, a chain of `T_k − 1` XORs. The inputs are distinct read outputs and the
  chain's own partial sums, all distinct wires. No two gates have the same inputs, since different chains read
  different bits. Nothing folds or merges: `G_A,j = Σ_k N_k·(T_k − 1)` exactly.
* **Address arithmetic.** None: every address is a constant base plus raw query wires (rules §3, "a computed
  offset plus a hard-wired integer constant base"; the offset here is a vector of input wires, with no decoding).

### 4.3 Query: `G_Q = DecTop(c, e1) + Dec(e2) + Dec(e3) + m`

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

### 4.4 Reconstruction: `G_R = 3·m − 1`

Inputs: the state lines `dec_k[j]` and the two answers. For each `k`:

* `v_k[j] = z_k[j] ⊕ z_k'[j]`: `N_k` gates;
* `s_k = ⊕_{j ∈ [N_k]} (dec_k[j] ∧ v_k[j])`, `N_k` ANDs and a chain of `N_k − 1` XORs; since exactly one line
  `dec_k[i_k]` is 1, `s_k = v_k[i_k] = z_k[i_k] ⊕ z_k'[i_k]`.

Output `(s_1 ⊕ s_2) ⊕ s_3`: 2 gates. Total `Σ_k (3·N_k − 1) + 2 = 3·m − 1`. All inputs of all gates are distinct
non-complementary wires, and no two gates share function and inputs: exact.

### 4.5 The scored costs

`W = w·R_j + G_A,j = Σ_k N_k·T_k + Σ_k N_k·(T_k − 1) = Σ_k N_k·(2T_k − 1)` (both servers equal), `S = S_j`,
`C = 2m`, `L = G_Q + G_R`, `P = S_j + G_P,j`.

## 5. No padding (rules §5)

1. **Stored bits.** Every stored bit is an entry `E_{k,t}[u][r]`, and none is constant (each contains its offset
   bit). On every execution whose query has `u_t = u`
   (such queries exist), its block is read and the bit feeds an XOR gate of the chain of row `r`. No gaps: tables
   follow each other block-aligned, because every `N_k` is a multiple of `w`.
   - Some entries are copies of the offset bit (those with `ua = ∅` or `ub = ∅`). They are read and used on the
     executions whose mask has an empty part in that tile; they are not unused copies.
2. **Message bits.** The messages are those of the plain cube scheme.
   - Every query bit is an independent uniform coin, or a coin XOR a decoder line. No query bit equals another on
     every execution.
   - Every query bit is a wire of some read address, so it changes which block is read and thus the answer for a
     suitable database.
   - Every answer bit `z_k[j]` is used by the reconstruction (through `v_k[j]`, selected when `i_k = j`).
   - No two answer bits are equal on every execution: they are XORs over different, query-dependent sets of cells.
3. **Gates and reads.**
   - *Preprocessing:* every gate feeds stored entries, and changing it to `0, 1, a, ¬a, b, ¬b` changes a stored
     entry on some database. It is a XOR of two inputs that are distinct sets of cells, so each replacement differs
     on a suitable database.
   - *Answer:* each chain XOR depends linearly on both its inputs, which are independent read outputs (for a
     suitable database), so each replacement changes `z_k[r]` on some execution. Removing a read node changes the
     chain.
   - *Client:* as in the plain cube scheme (§4.3, §4.4).
   - Mechanically, `costs.single_gate_scan` tries every replacement `{0, 1, a, ¬a, b, ¬b}` of every gate of every
     built circuit (§6) and finds no removable gate. It is an event-driven re-evaluation of each gate's fan-out
     cone; it was cross-checked against a brute-force re-evaluation on random circuits.
4. **Static duplicate reads:** none; different read nodes have disjoint address ranges.
5. **Error-only subcircuits:** none; both errors are zero.

## 6. Cost script and small-case test (`costs.py`)

`costs.py` (standard library, exact integers) evaluates exactly the expressions of §0 (`ct_point`, from the
chunk-size multisets; `cube_GQ`, `cube_GR`, `Dec`, `DecTop`). `small_case_test()` runs:

* `client_small_test()` at `(c, e1, e2, e3) ∈ {(1,2,2,2), (1,2,2,3), (1,2,3,2), (1,3,2,2), (9,2,2,2)}`:
  1. builds the query circuit, checks `G_Q`, and checks `q_1 = T`, `q_2 = T ⊕ v(i)` and the state lines on every
     index and every coin string (all `2^12` strings at `m = 12`; 128 strings otherwise). For `m = 12` it also
     checks that `q_2` runs over all `2^m` strings once per index. Scans the circuit.
  2. builds the reconstruction circuit, checks `G_R`, and runs the protocol on every index for sampled coin
     strings and 9 databases (answers from the definition of `z`). It asserts the output `x_i` and scans the
     circuit.
* `ct_small_test()` at `(c, e1, e2, e3, γa, γb) ∈ {(9,2,3,3,2,2), (9,2,3,3,2,3), (9,2,3,3,3,2), (1,3,3,3,3,2),
  (9,2,3,4,3,3), (9,2,4,3,3,3)}` with word size `w = 4` (sides `36 × 8 × 8`, `8 × 8 × 8`, `36 × 8 × 16` and
  `36 × 16 × 8`). These cover the chunk layouts of the listed points: remainder chunks of size 1 and 2, pairing
  along `a` with a remainder on the paired side, pairing along `b` with a remainder on the paired side, and
  `c = 9` and `c = 1`:
  1. builds the preprocessing circuit, checks `S_j` and `G_P,j` against `ct_point`, and evaluates it on 12
     databases (8 pseudo-random, all-ones, 3 unit), checking every stored entry against its definition. Runs the
     scan on 40 databases.
  2. builds the answer circuit and checks `R_j`, the block count and `G_A,j`. It evaluates the circuit with every
     read resolved from its address (base plus offset wires, checked to lie in `[0, S_j/w)`) on 64 queries × 12
     databases, and compares `z` with the definition. Scans the circuit.
  3. runs the whole protocol (query circuit → both answer circuits over the stored string → reconstruction
     circuit) on 256 distinct indices (including `0` and `n0 − 1`), 2 coin strings and 2 databases, and asserts the output
     `x_i`.

The `small_case_test` run takes about 28 s and peaks at about 125 MB. The `size` run prints the 8 native points.

## 7. Native points (`n = 10^16`)

All points use `c = 9` and `(e1, e2, e3) = (15, 17, 18)`, so `N1 = 9·2^15 = 294,912`, `N2 = 2^17 = 131,072` and
`N3 = 2^18 = 262,144`. These are multiples of `w`; then `m = 688,128` and
`n0 = 9·2^50 = 10,133,099,161,583,616`. For every point, `C_q = C_a = 688,128`,
`G_Q = 328,161 + 131,960 + 263,312 + 688,128 = 1,411,561` and `G_R = 2,064,383`, so `C = 1,376,256` and
`L = 3,475,944`. Each point is used with the pad conversion; the candidates' scores were checked with
`checkers/depir_point.py`.

| id | `(γa, γb)` | `S_j` | `R_j = B_j` | `G_A,j` | `G_P,j` | W | P | L |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `ct9x15_17_18_g22` | (2, 2) | 121,597,189,939,003,392 | 231,928,233,984 | 7,599,824,370,499,584 | 78,531,518,502,273,024 | 15,199,648,741,687,296 | 200,128,708,441,276,416 | 3,475,944 |
| `ct9x15_17_18_g23` | (2, 3) | 162,129,277,347,692,544 | 154,620,002,304 | 5,066,588,234,809,344 | 133,418,610,679,873,536 | 10,133,176,470,306,816 | 295,547,888,027,566,080 | 3,475,944 |
| `ct9x15_17_18_g33` | (3, 3) | 216,172,094,919,278,592 | 103,080,263,682 | 3,377,734,079,643,648 | 192,527,861,868,527,616 | 6,755,468,159,975,424 | 408,699,956,787,806,208 | 3,475,944 |
| `ct9x15_17_18_g34` | (3, 4) | 324,258,760,853,815,296 | 77,309,607,936 | 2,533,281,232,158,720 | 321,725,415,196,459,008 | 5,066,562,465,005,568 | 645,984,176,050,274,304 | 3,475,944 |
| `ct9x15_17_18_g44` | (4, 4) | 486,388,759,756,013,568 | 57,982,058,496 | 1,899,956,092,108,800 | 483,222,166,268,018,688 | 3,799,912,184,905,728 | 969,610,926,024,032,256 | 3,475,944 |
| `ct9x15_17_18_g45` | (4, 5) | 778,216,325,636,947,968 | 46,386,118,656 | 1,519,980,335,431,680 | 812,161,225,998,729,216 | 3,039,960,671,551,488 | 1,590,377,551,635,677,184 | 3,475,944 |
| `ct9x15_17_18_g66` | (6, 6) | 3,458,713,936,421,978,112 | 25,770,459,138 | 844,446,404,345,856 | 3,543,997,856,485,146,624 | 1,688,892,809,379,840 | 7,002,711,792,907,124,736 | 3,475,944 |
| `ct9x15_17_18_g67` | (6, 7) | 5,929,225,540,126,113,792 | 22,089,133,500 | 723,816,725,839,872 | 6,138,395,703,875,469,312 | 1,447,633,452,367,872 | 12,067,621,244,001,583,104 | 3,475,944 |

(`U_j = w·R_j`; both servers identical.) `S` ranges from `12.2·n` to `593·n` (all within `1000·n`), and `W` from
`1.52·n` down to `0.145·n`. Why these sides: the cube's top side must be a multiple of `w` for the row blocks of
table 0, so `9·2^15` is used instead of `9·2^14` (which a plain cube without tables can use).

## 8. Relation to published work

* **Source.** Chor, Goldreich, Kushilevitz, Sudan, *Private Information Retrieval* (FOCS 1995; J. ACM 1998): the
  covering-code emulation of the 3-dimensional cube scheme by two servers. Precomputing all subset sums of small
  groups ("four Russians") to speed up PIR servers is folklore. In the PIR setting it appears in Beimel, Ishai and
  Malkin (CRYPTO 2000), who give two-server schemes with preprocessing and reduced server work.
* **What is new here.**
  - The specific product-tile tables for the cube's three answer families. Each read address is a slice of the
    raw query, so no address arithmetic is needed.
  - The shared-offset construction. It makes every stored entry depend on the database (no constant entries)
    and every preprocessing gate a distinct function, with no correction term.
  - The explicit circuits, layout and exact counts in this cost model.
* No accepted prior result is cited.
