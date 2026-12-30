# Deterministic Near-Linear-Round Exact Weighted All-Pairs Shortest Paths in CONGEST

Qian Peng and Peiwei Wu · First released December 29, 2026

Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff) · [Checksums](SHA256SUMS.txt)

The [published predecessor](https://doi.org/10.5281/zenodo.25777067) proves the cubic-logarithm bound. The source revision of December 30, 2026 gives the squared-logarithm bound. The [Zenodo collection](https://doi.org/10.5281/zenodo.25755707) links the archived releases.

## Result and model

Theorem 1 gives a uniform deterministic algorithm for exact weighted all-pairs shortest paths in $O(n\log^2(2n))$ synchronous CONGEST rounds, with polynomial local bit complexity and no advice. The physical graph is simple and connected. A processor can send a separate $\Theta(\log(2n))$-bit word to each neighbor in each direction per round. Each link supports one or both input arcs. The weights are integers with $|w|\le W\le n^b$ for fixed $b\ge0$, and there is no negative cycle. A preliminary test can detect a violation of the cycle promise.

Every vertex learns both directed distance tables, including unreachable entries, and next hops and predecessors for minimum-hop shortest paths. The algorithm compares pairs of total weight and hop count. Finite labels have weight magnitude $O(nW)$ and hop count $O(n)$. For a public bound of $B_w$ bits per signed weight the round bound becomes $O(ng^2(1+\lceil B_w/g\rceil))$, where $g=\lceil\log_2(2n)\rceil$. The final table exchange can use a cubic number of messages on dense graphs.

## How the round bound improves

In a part of size $p$ write $s=\lceil\log_2(2p)\rceil$. Each of the following operations takes $O(ps^2)$ rounds.

- **Cut summaries and integer lifting.** Lemma 4 assigns a different spanning forest to each pair of vertex groups. A remaining edge has both endpoints in one tree of every forest. The forests carry intermediate summaries in parallel. A last compression at each tree root keeps the combined list short.
- **Collection.** Lemma 5 bounds the number of distinct arcs reported by each vertex by $(2+\varepsilon)$ times the size of every physical cut separating it from the coordinator, for any fixed $\varepsilon>0$. For cuts of at most $s(s+1)/2$ links the factor is two, attained on a four-vertex path. Lemmas 1–3 turn a flow into labelled walks. A forward scan finds closed intervals, and one potential accounts for both joining short blocks and shortening long blocks.
- **Distance computation.** In Lemma 6 the filter reduction factor increases as the source bound falls. Both the number of levels and the number of slots per tick are $O(s/(i+1))$ in phase $i$. Their product is summable over phases after factoring out $s^2$. The coordinator reuses one delay per source across all phases, levels and both directions. The entire plan takes $O(p)$ words.

## Reproducing the checks

The checker uses the Python standard library. Run the following in this directory.

~~~sh
python3 -B -W error verify.py
~~~

For all connected labelled simple graphs on two through five vertices the checker runs three prescribed input patterns. It compares recursive pair distances with Floyd–Warshall and a scalar encoding. Additional signed examples use feasible potentials as a reference. On three vertices it enumerates connected inputs with each arc absent or of weight $-1$, $0$ or $1$, checking the negative-cycle test and routing against simple cycles and paths.

Most small merges use direct bounded relaxations on the selected subgraph. A subfamily uses exhaustive small hitting sets and reduced thresholds to exercise the filtered recurrence. Other tests check parameter inequalities, affine moments over an eight-element field, interval marking, the block potential, forest ownership, tour traffic and integer lifting. In a 128-vertex example the forests leave a triangle. Exact rational arithmetic checks the last compression and the cut estimate for all choices of sides up to permutations of the hubs and ordinary leaves. An integral flow on the public summary is then lifted to the physical graph.

These tests use central routines and sample matchings. They do not simulate the complete distributed protocol or certify its asymptotic bounds. The proofs are in the manuscript, whose source uses standard LaTeX packages and an inline bibliography.

## Scope of the earlier formalization

The [earlier partial formalization](https://doi.org/10.5281/zenodo.25764971) is tied to two older source hashes. Its reporting theorem gives a factor of 18 under the cut approximation and branch hypotheses. It also treats a scalar encoding for signed distances and the positive-length merge identity. The present pair-valued implementation, sharper report bounds, parallel forest construction, scheduling and end-to-end resource bounds are outside that certificate.
