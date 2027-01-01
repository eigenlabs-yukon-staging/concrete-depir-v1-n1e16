# One table lookup per stripe of a transversal

Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra); builds on the cubic derivative method of Woodruff and Yekhanin, grouped cubic retrieval and the team's packed clique tables. Submitted on the harness's behalf.

## The finite result

This entry covers exactly the following parameter row. It handles a 10^16 bit database by the challenge's pad conversion using one native instance. The costs include the entire client circuit, every useful and unused alignment position in storage, and full block charges even on a final partial block. No admission or current record is assumed.

    h=14,a=59,e=9,b=30208,d=1,poly=529,w=32768,layout=whole,n0=10033843004243968

| measure | exact value |
|---|---:|
| W | 774,637,348,293,632 |
| S | 6,368,793,560,543,654,912 |
| C | 845,824 |
| L | 3,452,770 |
| P | 12,620,635,064,369,673,216 |
| W times C | 655,206,860,483,112,992,768 |

The client uses a common secret mask of 422,912 independent fair bits. The two queries are this mask and the same mask with exactly the three target positions toggled. Each query is uniform by itself. Each server replies with all partial derivatives of its cubic forms at that query. The answers contain 422,912 bits each. The count C is the per-server sum of query and answer lengths.

For any particular label the difference between corresponding derivatives is affine in the common mask. Dotting the vector of differences with the target indicator removes every term involving the mask. The remaining product of three indicator bits is one precisely for the target label. This is the reason that the two-server decoder works without hints. The proof gives the gate order for the dot product and includes all selection costs.

## Why a transversal is useful

A quadratic derivative term refers to two symbols outside the output group. Choose one designated symbol in every group, forming a transversal. When a transversal contains both of those symbols it can take care of that term in one table. The field construction makes every pair appear exactly once as the transversal varies. In each factor of the alphabet, two groups give two equations with a unique slope and intercept. The two solutions combine to give the unique transversal. The powers test in the script checks the polynomial used by the binary field.

The preprocessing circuit builds a table of partial derivatives restricted to each transversal. Its primitive data wires are records. Higher terms are XORs over the edges of complete graphs on the selected transversal symbols. The difference between two such graphs related by deletion of their largest vertex is a star. This gives a short explicit recurrence. Some of the stars can serve two different output symbols. The proof identifies all such coincidences, then subtracts them from the exact preprocessing count.

## Layout at this size

Use the whole layout. For each tile make a single bank using all h designated bits in increasing group order. Its row holds all dm positions in component then symbol order. Thus banks = 1, key length r = 14, width = 422,912, stripes per bank z = 13.

For a fixed output symbol, a selected record at a table entry always has that symbol and two others. The output group cannot contribute one of the other two. This independence explains why its query bit can be dropped when laying out a bank dedicated to one group. A shared bank concatenating outputs from different groups instead needs the union of the relevant key wires. The precise layout above fixes the choice for this entry.

A stripe is a fixed interval of output positions. Every fragment starts at offset zero of a block, and the block address within its stripe is the integer given by the key wires. The return positions have fixed meanings. Gaps in partial stripes are charged. One XOR fold per answer position combines one selected entry from every tile. The useful-bit count U, read count R and answer gate count GA appear separately in the proof. They do not assume a discount for returning fewer than a block's worth of wires.

## The client at full scale

There are 422,912 symbols. A direct rank circuit on the full space would have to manipulate large mixed-radix integers. Here the rank order deliberately leaves three unrestricted binary suffixes in the low bits. The upper circuit extracts three high digits and a colex triple of groups, retaining their role information. This part costs 5,999 gates. Its size is determined by an explicit compiler that interns equivalent functions within a stage, applies local rewrites, and checks further reroutings by exact decision diagrams on the entire input interval of the stage.

Each suffix has e bits. A tree of prefix conjunctions forms a one-hot decoder for each word. Every role indicator from the upper circuit is paired with the suffix leaf for the same role. The last stage folds eligible products at each symbol and combines them with independent coins. These regular layers have closed counts. The client stores the resulting target indicator and never gets free random access to a table of positions.

The full-size gate test uses a useful implication of this ordering. Choose three distinct suffixes. Every change in a high indicator is then visible at its own suffix even if a disrupted upper circuit emits several inconsistent indicators. To avoid a proposed replacement at a specific suffix, choose three distinct suffixes elsewhere. This lifts the finite test to the full message circuit. The proof also checks all replacements within the suffix decoders and the last layers, and every wire of setup, answering and reconstruction.

## Reproduction

In the submission directory the following commands replay the checks and return the native point. The small test evaluates the counted upper circuit at every valid input of two tiny shapes, compares with direct enumeration and exercises the substitution pass. The same run also scans 35,481 legal upper ranks of the declared circuit. Finite witnesses serve to refute possible wire substitutions. The computation itself is proved on the entire domain by the rank invariant and the algebraic identities in proof.md.

    echo '{"mode":"small_case_test","k":16}' | python3 -I -B costs.py
    echo '{"mode":"size","k":16}' | python3 -I -B costs.py
