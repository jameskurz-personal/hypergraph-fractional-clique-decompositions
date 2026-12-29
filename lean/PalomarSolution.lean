module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent

/-!
# The optimal exponent for fractional clique decompositions of hypergraphs: Palomar solution

An `r`-graph on `n` vertices is a finite set of `r`-element subsets of `Fin n`. Theorem 1.1 is
unconditional: for all `q > r ≥ 2`, minimum codegree `(1 - c(r) / q^(r-1)) n` forces a fractional
`K_q^(r)`-decomposition, for every `n`. Theorem 1.2 and Corollary 1.3 carry Theorem 1.6 of
Henderson and Postle, arXiv:2512.04071, as the visible hypothesis `HendersonPostle r`.

Definitions and statements repeat `PalomarChallenge.lean`. Every proof is a term.
-/

@[expose] public section
noncomputable section
namespace PalomarOptimalExponent
open Finset

/-- Every edge of `G` has exactly `r` vertices. -/
def IsUniform {n : ℕ} (r : ℕ) (G : Finset (Finset (Fin n))) : Prop := ∀ e ∈ G, #e = r

/-- The number of edges of `G` that contain `S`. -/
def degree {n : ℕ} (G : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ := #{e ∈ G | S ⊆ e}

/-- The minimum codegree condition `δ_{r-1}(G) ≥ d`. -/
def MinCodegree {n : ℕ} (r : ℕ) (G : Finset (Finset (Fin n))) (d : ℝ) : Prop :=
  ∀ S : Finset (Fin n), #S = r - 1 → d ≤ degree G S

/-- `Q` is the vertex set of a copy of `K_q^(r)` in `G`. -/
def IsClique {n : ℕ} (r q : ℕ) (G : Finset (Finset (Fin n))) (Q : Finset (Fin n)) : Prop :=
  #Q = q ∧ ∀ e ⊆ Q, #e = r → e ∈ G

/-- Nonnegative weights on the `q`-cliques of `G` with total weight one on every edge. -/
def FracDecomposable {n : ℕ} (r q : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∃ w : Finset (Fin n) → ℝ, (∀ Q, 0 ≤ w Q) ∧ (∀ Q, ¬ IsClique r q G Q → w Q = 0) ∧
    ∀ e ∈ G, ∑ Q with e ⊆ Q, w Q = 1

/-- The explicit constant `c(r) = (r-1)! / (16 (12r)^(r-1))`. -/
def explicitConstant (r : ℕ) : ℝ := ((r - 1).factorial : ℝ) / (16 * (12 * r) ^ (r - 1))

/-- The fractional `K_q^(r)`-decomposition threshold. -/
def fracThreshold (r q : ℕ) : ℝ :=
  sInf {c : ℝ | ∀ (n : ℕ) (G : Finset (Finset (Fin n))), IsUniform r G →
    MinCodegree r G (c * n) → FracDecomposable r q G}

/-- `K_q^(r)`-divisibility. -/
def Divisible {n : ℕ} (r q : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ S : Finset (Fin n), #S < r → (q - #S).choose (r - #S) ∣ degree G S

/-- A `K_q^(r)`-decomposition: `q`-cliques of `G` covering each edge exactly once. -/
def Decomposable {n : ℕ} (r q : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∃ D : Finset (Finset (Fin n)), (∀ Q ∈ D, IsClique r q G Q) ∧ ∀ e ∈ G, ∃! Q, Q ∈ D ∧ e ⊆ Q

/-- The statement of Henderson and Postle, arXiv:2512.04071, Theorem 1.6, for uniformity `r`.
It is used only as a hypothesis. -/
def HendersonPostle (r : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, r < q → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Finset (Finset (Fin n)), IsUniform r G → Divisible r q G →
      MinCodegree r G (max (fracThreshold r q + ε) (1 - c / (q.choose (r - 1) : ℝ)) * n) →
      Decomposable r q G

/-- An `(n, q, r)`-Steiner system: `q`-sets covering each `r`-set exactly once. -/
def IsSteiner (n q r : ℕ) (D : Finset (Finset (Fin n))) : Prop :=
  (∀ Q ∈ D, #Q = q) ∧ ∀ e : Finset (Fin n), #e = r → ∃! Q, Q ∈ D ∧ e ⊆ Q

/-- A partial `(n, q, r)`-Steiner system: `q`-sets covering each `r`-set at most once. -/
def IsPartialSteiner (n q r : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ Q ∈ P, #Q = q) ∧ ∀ e : Finset (Fin n), #e = r →
    ∀ Q ∈ P, ∀ Q' ∈ P, e ⊆ Q → e ⊆ Q' → Q = Q'

/-- The divisibility conditions for an `(n, q, r)`-Steiner system. -/
def Admissible (n q r : ℕ) : Prop := ∀ i < r, (q - i).choose (r - i) ∣ (n - i).choose (r - i)

/-- **Theorem 1.1, general form.** Codegree at least `(1-γ)n` with
`γ ≤ 1 / (16 C(12rq-1, r-1))` forces a fractional `K_q^(r)`-decomposition, for every `n`. -/
theorem fractional_general {q r n : ℕ} (hr : 2 ≤ r) (hqr : r < q) {γ : ℝ}
    (hγ : γ ≤ 1 / (16 * ((12 * r * q - 1).choose (r - 1) : ℝ)))
    {G : Finset (Finset (Fin n))} (hG : IsUniform r G)
    (hd : MinCodegree r G ((1 - γ) * n)) : FracDecomposable r q G :=
  OptimalExponent.fractional hr hqr hγ hG
    ((congrArg (fun m : ℕ => MinCodegree r G ((1 - γ) * m)) (Fintype.card_fin n)).mpr hd)

/-- **Theorem 1.1, explicit form.** Codegree at least `(1 - c(r) / q^(r-1)) n` suffices. -/
theorem fractional_explicit {q r n : ℕ} (hr : 2 ≤ r) (hqr : r < q)
    {G : Finset (Finset (Fin n))} (hG : IsUniform r G)
    (hd : MinCodegree r G ((1 - explicitConstant r / (q : ℝ) ^ (r - 1)) * n)) :
    FracDecomposable r q G :=
  OptimalExponent.fractional_explicit hr hqr hG hd

/-- **Theorem 1.1, threshold form.** `δ*(K_q^(r)) ≤ 1 - c(r) / q^(r-1)`. -/
theorem fracThreshold_le {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) :
    fracThreshold r q ≤ 1 - explicitConstant r / (q : ℝ) ^ (r - 1) :=
  OptimalExponent.fracThreshold_le hr hqr

/-- The infimum is genuine: every density above the threshold has the decomposition property. -/
theorem fracThreshold_spec {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) {c : ℝ}
    (hc : fracThreshold r q < c) (n : ℕ) (G : Finset (Finset (Fin n))) (hG : IsUniform r G)
    (hd : MinCodegree r G (c * n)) : FracDecomposable r q G :=
  OptimalExponent.fracThreshold_spec hr hqr hc n G hG hd

/-- **Theorem 1.2.** Given Theorem 1.6 of Henderson and Postle, codegree at least
`(1 - C / q^(r-1)) n`, with `C` depending only on `r`, forces a `K_q^(r)`-decomposition of every
large `K_q^(r)`-divisible `r`-graph. This is Conjecture 1.1 of arXiv:2510.07225. -/
theorem glock_kuhn_osthus {r : ℕ} (hr : 3 ≤ r) (hHP : HendersonPostle r) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, r < q → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ G : Finset (Finset (Fin n)), IsUniform r G → Divisible r q G →
        MinCodegree r G ((1 - C / (q : ℝ) ^ (r - 1)) * n) → Decomposable r q G :=
  OptimalExponent.glock_kuhn_osthus hr hHP

/-- **Corollary 1.3.** Given the same theorem, a partial Steiner system with at most `C' n / q^r`
blocks on each `(r-1)`-set extends to a full one, for every large admissible `n`. -/
theorem steiner_completion {r : ℕ} (hr : 3 ≤ r) (hHP : HendersonPostle r) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ q : ℕ, r < q → ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n q r →
      ∀ P : Finset (Finset (Fin n)), IsPartialSteiner n q r P →
        (∀ S : Finset (Fin n), #S = r - 1 → (degree P S : ℝ) ≤ C' * n / (q : ℝ) ^ r) →
        ∃ D, P ⊆ D ∧ IsSteiner n q r D :=
  OptimalExponent.steiner_completion hr hHP

end PalomarOptimalExponent
