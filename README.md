# Fractional Clique Decompositions of Dense Hypergraphs at the Optimal Exponent

**James Kurz** · Independent Researcher · james.kurz@gmail.com · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Suppose you want to form teams so that every group of three people works together in exactly one team. When everyone can work with everyone, this is possible for all large numbers of people that pass a simple counting test. In practice some groups are off limits. This project shows how many can be ruled out while a balanced schedule still exists, with teams allowed to meet part-time, and it finds the right rule for how that number shrinks as teams get bigger.

For groups of three, doubling the team size divides the share of groups you can safely lose by about four. A landmark guarantee from 2016 divided it by 64. Recent work came as close to four as you like without reaching it. We reach it, for groups of every size and for any number of people. No smaller rate of loss is possible.

The core proof takes about two pages. It draws a random team in which every permitted group appears exactly as often as pure chance would allow, and no forbidden group ever appears. Only one formula could do this. It is a long sum of alternating plus and minus terms, and the key step shows that the total is always positive. The same idea gives new completion results for Steiner systems and other block designs, the structures behind balanced experiments and many error-correcting codes.

[Read the paper (PDF)](paper/paper.pdf) · [Lean proof](lean/OptimalExponent.lean) · [Formal statements only](lean/PalomarChallenge.lean) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25760524) · [Hexagon](https://hexagonmath.org/abs/2612.11358)

## Main results

An *r-graph* on n vertices is a collection of r-element sets of vertices, called edges. Its *minimum codegree* is the smallest number of edges containing any given r−1 vertices. A *q-clique* is a set of q vertices all of whose r-subsets are edges. A *fractional decomposition* puts nonnegative weights on the q-cliques so that the weights over each edge add up to exactly 1. In the picture above, r is the size of a group, q is the size of a team, and teams may be used part-time.

**Theorem 1.1.** Let q > r ≥ 2 and c(r) = (r−1)! / (16·(12r)^(r−1)). Every r-graph on n vertices with minimum codegree at least (1 − c(r)/q^(r−1))·n has a fractional decomposition into q-cliques. This holds for every n.

| | Codegree that is enough | Applies to |
|---|---|---|
| Glock, Kühn, Lo and Osthus, 2016 | 1 − C/q^(2r) | exact decompositions, large n |
| Barber, Kühn, Lo, Montgomery and Osthus, 2017 | 1 − C/q^(2r−1) | fractional decompositions |
| Delcourt, Lesgourgues and Postle, 2025 | 1 − C/q^(r−1+ε), for every ε > 0 | fractional decompositions |
| This paper | 1 − C/q^(r−1) | fractional, and exact for r ≥ 3 and large n |

Exact decompositions come from a theorem of Henderson and Postle ([arXiv:2512.04071](https://arxiv.org/abs/2512.04071), Theorem 1.6), which turns fractional decompositions into exact ones. Combined with Theorem 1.1 it gives, for r ≥ 3:

- **Theorem 1.2.** Every large r-graph that passes the divisibility test and has minimum codegree at least (1 − C/q^(r−1))·n splits exactly into q-cliques, where C > 0 depends only on r. This is the sufficient condition in the hypergraph Nash-Williams conjecture of Glock, Kühn and Osthus.
- **Corollary 1.3.** Every partial (n, q, r)-Steiner system with at most C′n/q^r blocks on each set of r−1 points can be completed, for every large n that passes the divisibility test.

**Sharper constants and extensions.** Section 5 of the paper goes further under the same kind of condition.

- The constant in Theorem 1.1 improves to 1/15 for r = 2, 1/400 for r = 3, and (r−1)! / (2r·(6r)^(r−1)) for r ≥ 4. For graphs (r = 2), our companion paper [Pair-Marginal Extension and Fractional Clique Decompositions of Partite Graphs](https://github.com/jameskurz-personal/pair-marginal-extension-partite-cliques) sharpens the graph constant further to 1/(8q + O(log q)) at the same optimal 1/q order.
- The clique weights can be spread as evenly as possible, up to a constant factor, and can meet slightly uneven targets on the edges.
- The q-clique can be replaced by any r-graph F with q vertices and at least one edge.
- There are always edge-disjoint copies of F covering almost every edge, with no divisibility test.
- For r ≥ 3, the exact results, which rely on Henderson and Postle, extend to designs built from several prescribed layers.

## Machine-checked verification

Lean is a proof assistant: a program that accepts a proof only if every step follows from the rules of logic. You need Python 3.9 or later and [elan](https://github.com/leanprover/elan), which installs the right version of Lean. To rebuild the PDF as well, install [tectonic](https://tectonic-typesetting.github.io).

```sh
(cd lean && lake exe cache get)   # first time only: downloads compiled Mathlib
./verify_all.sh
```

The script does five things. After the first download it takes about a minute on a recent laptop.

1. Tests the lemmas and the numerical estimates in exact fractions, with no rounding.
2. Builds the Lean 4.37.0 proof, treating warnings as errors.
3. Confirms that the proof uses only Lean's three standard axioms.
4. Replays the compiled proof through the Lean kernel with `leanchecker`.
5. Confirms that the proved statements match the statement-only file.

## Repository layout

| Path | Contents |
|---|---|
| [`paper/`](paper/) | The manuscript, in LaTeX and PDF |
| [`lean/OptimalExponent/`](lean/OptimalExponent/) | The formal proof, in Lean 4.37.0 with Mathlib v4.37.0 |
| [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean) | Definitions and theorem statements, with the proofs left out |
| [`lean/PalomarSolution.lean`](lean/PalomarSolution.lean) | The same statements, each proved from the library |
| [`scripts/verify_lemmas.py`](scripts/verify_lemmas.py), [`scripts/verify_host.py`](scripts/verify_host.py) | Exact tests of Sections 2 to 4 |
| [`scripts/verify_sharp_constants.py`](scripts/verify_sharp_constants.py) | Exact tests of Section 5 |
| [`formalization.yaml`](formalization.yaml) | Metadata for the formalization |

## About

**What is proved where.** Theorem 1.1, with the constant c(r) stated above, and every lemma behind it are proved in Lean. Theorem 1.2 and Corollary 1.3 are proved in Lean as consequences of Henderson and Postle's Theorem 1.6, which appears as an explicit hypothesis called `HendersonPostle`. That theorem is from a preprint, and we have not checked its proof. The sharper constants and the other results of Section 5 are proved in the paper but not in Lean. The Python script checks their numerical steps exactly and tests the lemmas on small cases.

**What remains open.** Glock, Kühn and Osthus conjectured a matching lower bound for exact decompositions. For r ≥ 3 the known examples fall short of one by a factor of log q. We do not claim that our constants are best possible. In the exact results the limiting constant is the one in Henderson and Postle's theorem, so the sharper values in Section 5 improve only the fractional ones. For graphs, better bounds are known for triangles and for cliques on four vertices.

**How it was made.** The argument, the Lean proof and the text were developed with substantial assistance from AI systems, principally Anthropic's Claude, under the direction of James Kurz, who takes full responsibility for the content. Separate AI models reviewed earlier drafts and prompted corrections. The paper has not yet been peer reviewed.

**Licence.** Code is released under the [MIT License](LICENSE). The manuscript is released under [CC BY 4.0](paper/LICENSE).
