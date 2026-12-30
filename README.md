# Deterministic Near-Linear-Round Exact Weighted All-Pairs Shortest Paths in CONGEST

Qian Peng and Peiwei Wu

Preprint · December 29, 2026

Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

[Zenodo collection](https://doi.org/10.5281/zenodo.25755707) · [Earlier manuscript and partial formalization](https://doi.org/10.5281/zenodo.25764971). The linked record contains the earlier $O(n\log^{10}(2n))$ result. The stronger bound below is proved in the source in this directory.

## Result

Theorem 1 gives a uniform deterministic algorithm for exact weighted all-pairs shortest paths in $O(n\log^3(2n))$ rounds with polynomial local bit complexity and no advice. The synchronous physical network is simple and connected. In each round a vertex can send a different word to each neighbor, with one word of $\Theta(\log(2n))$ bits available in each direction. Each physical link supports one or both input arcs. The integer weights satisfy $|w|\le W\le n^b$ for fixed $b$. The input has no negative cycle.

Every vertex obtains the distances to and from every vertex, including unreachable pairs, and next-hop and predecessor tables. Finite distance calculations have magnitude $O(n^2\max\{1,W\})$. The algorithm can detect a negative cycle if the promise fails. For longer inputs with a public bound of $B_w$ bits per weight, serialization costs a factor $O(1+\lceil B_w/\log_2(2n)\rceil)$. The theorem concerns rounds. The exchange of distance tables can use a cubic number of messages.

At a merge, Lemma 5 bounds the number of distinct arcs reported by each vertex by $8/3$ times the size of any physical cut separating it from the coordinator, using the cut approximation proved in Lemma 4. Choosing the compression accuracy for any fixed $\varepsilon>0$ brings the factor down to $2+\varepsilon$. A four-vertex path forces a factor of at least two for this reporting rule. Lemmas 1–4 implement collection by integer flows and scheduled walks, including repeated uses of a link. Lemma 6 lets the coordinator describe the landmark sets, filters and delays without broadcasting a distance matrix.

## Reproducing the finite checks

The checker uses only the Python standard library. In this directory run

~~~sh
python3 -B -W error verify.py
~~~

It checks recursive distance merges against Floyd–Warshall for all connected labelled simple physical graphs on two through five vertices with three prescribed input patterns per graph. It also exercises larger graphs, signed paths, zero-weight ties and unreachable pairs. A separate three-vertex enumeration compares negative-cycle detection, decoding and routing with simple cycles and paths for all connected inputs with each arc absent or of weight $-1$, $0$ or $1$.

The checker finds small balanced cut witnesses and hitting sets by exhaustive search. It uses smaller filter thresholds to exercise repeated sends. It tests both floor rounding and lifting in integer units on centrally generated summary trees. It compares the interval selection rule with direct overlap tests, tests moment and error calculations for affine maps over an eight-element field and follows one triangle through the rational barrier construction by exact two-dimensional matrix arithmetic.

These are finite tests of mathematical steps. They do not simulate all distributed messages, establish the asymptotic bounds or measure implementation speed. The source uses standard LaTeX packages and an inline bibliography. The [checksums](SHA256SUMS.txt) cover the source, checker and accompanying metadata in this directory.

## Scope of the archived Lean 4 companion

The [archived Stage 1 bundle](https://doi.org/10.5281/zenodo.25764971) is tied to the two earlier manuscript sources identified by its own hashes. It establishes the earlier bound of 18 times the cut size for the reporting rule under the section hypotheses. It includes results on signed distances, the merge identity and several other subproblems. Distributed execution and resource accounting are among its open obligations.

The archive does not certify the present source. In particular the sharper report and arithmetic bounds, the scheduling and compression constructions, polynomial local bit complexity and the round bound in Theorem 1 are proved analytically here. For the historical evidence use the matching manuscript and instructions in the archived record.
