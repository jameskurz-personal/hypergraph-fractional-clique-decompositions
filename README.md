# Fractional Clique Decompositions of Dense Hypergraphs at the Optimal Exponent

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Doubling the target clique size quarters the share of missing triples our bound allows at each pair of vertices. Even with those gaps, weights on the cliques can cover each remaining triple exactly once in total.

[Read the paper (PDF)](paper/paper.pdf) · [Lean proof](lean/OptimalExponent.lean) · [Formal statements only](lean/PalomarChallenge.lean)

## Main results

An *r-graph* on $n$ vertices is a collection of $r$-element sets of vertices, called edges. Its *minimum codegree* is the smallest number of edges containing any given $r - 1$ vertices. A *$q$-clique* is a set of $q$ vertices all of whose $r$-subsets are edges. A *fractional decomposition* puts nonnegative weights on the $q$-cliques so that the weights over each edge add up to $1$.

**Theorem 1.1.** Let $q > r \ge 2$ and $c(r) = (r - 1)! / (16\cdot(12r)^{r - 1})$. Every $r$-graph on $n$ vertices with minimum codegree at least $(1 - c(r)/q^{r - 1})\cdot n$ has a fractional decomposition into $q$-cliques. This holds for every $n$.

For $r \ge 3$ this removes the $\varepsilon$ in the exponent $r - 1 + \varepsilon$ of Delcourt, Lesgourgues, and Postle (2025). The exponent $r - 1$ is optimal, with a logarithmic gap in the deficit between $q^{-(r - 1)}$ and $(\log q)/q^{r - 1}$.

> **Sequel (fractional threshold):** For the sharp fractional threshold $\delta_{r - 1}^*(K_q^{(r)}) = 1 - \Theta_r(\log q / q^{r - 1})$ closing the logarithmic factor in the fractional problem, see [`fractional-clique-threshold-hypergraphs`](https://github.com/jameskurz-personal/fractional-clique-threshold-hypergraphs). For exact integral decompositions, the Henderson–Postle transfer remains at order $q^{-(r - 1)}$.

Combined with Theorem 1.6 of Henderson and Postle ([arXiv:2512.04071](https://arxiv.org/abs/2512.04071)), Theorem 1.1 gives, for $r \ge 3$ and sufficiently large divisible hosts:

- **Theorem 1.2.** Every sufficiently large divisible $r$-graph with minimum codegree at least $(1 - C/q^{r - 1})\cdot n$ splits into edge-disjoint $q$-cliques, where $C > 0$ depends only on $r$.
- **Corollary 1.3.** Every partial $(n, q, r)$-Steiner system with at most $C' n/q^r$ blocks on each set of $r - 1$ points can be completed, for every sufficiently large divisible $n$.

Section 5 of the paper improves the fractional constants (including $1/15$ for $r = 2$ and $1/400$ for $r = 3$), extends the fractional construction to arbitrary motifs $F$, and gives approximate packings without divisibility.

## Reproducing the checks

```sh
(cd lean && lake exe cache get)   # first time only: downloads compiled Mathlib
./verify_all.sh
```

The script tests the lemmas and numerical estimates in exact fractions, builds the Lean 4.37.0 proof with warnings as errors, checks standard axioms, replays the proof with `leanchecker`, and verifies statement matching against `lean/PalomarChallenge.lean`.

## Layout

- [`paper/`](paper/): Manuscript (`paper.tex` and `paper.pdf`).
- [`lean/`](lean/): Lean 4.37.0 proof (`OptimalExponent/`), formal statements (`PalomarChallenge.lean`), and proof entry point (`PalomarSolution.lean`).
- [`scripts/`](scripts/): Exact-fraction Python checks for Sections 2–5 (`verify_lemmas.py`, `verify_host.py`, `verify_sharp_constants.py`).

## About

**Scope.** Theorem 1.1 (with $c(r) = (r - 1)! / (16\cdot(12r)^{r - 1})$) and every lemma behind it are proved in Lean 4.37.0. Theorem 1.2 and Corollary 1.3 are proved in Lean as consequences of Henderson and Postle's Theorem 1.6, which enters as an explicit hypothesis `HendersonPostle` from an external preprint whose proof we have not checked. The sharper constants and extensions in Section 5 are proved on paper and checked numerically in Python.

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof discovery, exposition, verification scripts, and Lean code. I have not checked every line of the proofs by hand, and the paper has not yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code and Lean files are released under the [MIT License](LICENSE). The manuscript is released under [CC BY 4.0](paper/LICENSE). Archival records: [Zenodo 10.5281/zenodo.25760524](https://doi.org/10.5281/zenodo.25760524) and [Hexagon 2612.11358](https://hexagonmath.org/2612.11358).
