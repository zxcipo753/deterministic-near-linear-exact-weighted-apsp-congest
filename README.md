# Deterministic Near-Linear-Round Exact Weighted All-Pairs Shortest Paths in CONGEST

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Preprint · December 29, 2026 · v1.0.0  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

## Result

Theorem 1 gives a deterministic algorithm for exact weighted all-pairs shortest paths in $O(n\log^{10}(2n))$ synchronous CONGEST rounds. The physical graph is connected and bidirectional. Arc directions constrain only the paths being measured. Integer weights satisfy $|w|\le W\le n^b$ for fixed $b$, and the input is promised to have no negative cycle. Each vertex can learn distances in both directions, including infinity, and obtain next-hop and predecessor tables. Local computation may take superpolynomial time.

At each merge, a coordinator learns a subgraph that preserves shortest paths crossing between children. Lemma 5 bounds each vertex's reports simultaneously for every cut separating it from the coordinator. Lemmas 1–4 turn those bounds into a delivery schedule on physical links. Lemma 6 gives a short plan for computing the distances on the selected graph.

## Reproduction

Use Python 3.8 or later. The checker needs only the standard library. Run the following in the directory containing the paper.

```sh
python3 -I -B verify.py
shasum -a 256 -c SHA256SUMS.txt
```

The checksum list covers the supplied PDF, its source, the checker, this README and the citation file. Check the original files before rebuilding. To typeset the self-contained source with Tectonic, run `tectonic main.tex`. A fresh PDF can differ in its creation timestamp.

## What the checker exercises

The checker enumerates all connected labelled simple physical graphs on two through five vertices. It uses three prescribed weight and arc patterns on each graph and nine additional inputs on six through eight vertices. The separate signed suite contains seven mutually reachable instances and two orientations of a path with unreachable pairs. On each three-vertex physical path the two arcs point either both into or both out of the middle vertex. One arc has weight $-1$. The expected distances follow directly because no two arcs compose.

| Observed event | Count |
| --- | ---: |
| Connected labelled physical graphs on 2–5 vertices | 771 |
| Nonnegative inputs, including the larger examples | 2,322 |
| Signed inputs, including two with unreachable pairs | 9 |
| Recursive merges compared with Floyd–Warshall | 5,293 |
| Reporter and cut checks | 77,869 |
| Detailed landmark and filter computations | 103 |
| Filter states checked | 7,412 |
| Flow tests | 93 |
| Packets traced to their sinks | 627 |
| Blocks shortened by dyadic deletions | 17 |
| Coefficient vectors in the prime-field example | 2,401 |

The detailed computations run on a subfamily. The other merges use all-source Bellman–Ford on the selected graph. The checker enumerates cuts to test small summaries and searches for balanced branches with minimum-cut witnesses. It follows flows and trails centrally. Separate examples exercise the span bound and conditional counts over a field of order seven.

The general sparsification theorem, distributed construction of the schedules, binary seed choices and asymptotic round bound are justified in the paper. The finite checks do not constitute an end-to-end simulation or a formal proof.

## Citation

Qian Peng and Peiwei Wu. *Deterministic Near-Linear-Round Exact Weighted All-Pairs Shortest Paths in CONGEST*. Preprint, December 29, 2026.

[Repository](https://github.com/zxcipo753/deterministic-near-linear-exact-weighted-apsp-congest)
