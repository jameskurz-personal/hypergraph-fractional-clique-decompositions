module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.Transversal
public import OptimalExponent.KeyLemma
public import OptimalExponent.Law
public import OptimalExponent.Fixing
public import OptimalExponent.Hypergraph
public import OptimalExponent.Host
public import OptimalExponent.Numerics
public import OptimalExponent.Fractional
public import OptimalExponent.Threshold
public import OptimalExponent.Decomposition

/-!
# The optimal exponent for fractional clique decompositions of hypergraphs

* `OptimalExponent.key_lemma`, `OptimalExponent.Z_pos`: Lemma 1
* `OptimalExponent.exists_law`, `OptimalExponent.law_superset`: Lemma 2
* `OptimalExponent.law_tail`: Lemma 3
* `OptimalExponent.fixing`: Lemma 4
* `OptimalExponent.fractional`, `OptimalExponent.fractional_explicit`,
  `OptimalExponent.fracThreshold_le`: Theorem 1.1
* `OptimalExponent.glock_kuhn_osthus`: Theorem 1.2, given Henderson and Postle, Theorem 1.6
* `OptimalExponent.steiner_completion`: Corollary 1.3, given the same theorem
-/
