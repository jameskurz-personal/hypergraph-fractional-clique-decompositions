module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.Threshold

/-!
# The Glock–Kühn–Osthus conjecture and completion of partial Steiner systems

Both results take Theorem 1.6 of Henderson and Postle, arXiv:2512.04071, as an explicit
hypothesis. That theorem is not proved here.
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

/-- `K_q^(r)`-divisibility: for every set `S` of `i < r` vertices, `C(q-i, r-i)` divides the
number of edges that contain `S`. -/
def Divisible {V : Type*} [DecidableEq V] (r q : ℕ) (G : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, #S < r → (q - #S).choose (r - #S) ∣ degree G S

/-- A `K_q^(r)`-decomposition: a set of `q`-cliques of `G` covering each edge exactly once. -/
def Decomposable {V : Type*} [DecidableEq V] (r q : ℕ) (G : Finset (Finset V)) : Prop :=
  ∃ D : Finset (Finset V), (∀ Q ∈ D, IsClique r q G Q) ∧ ∀ e ∈ G, ∃! Q, Q ∈ D ∧ e ⊆ Q

/-- The statement of Henderson and Postle, arXiv:2512.04071, Theorem 1.6, for uniformity `r`. -/
def HendersonPostle (r : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, r < q → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Finset (Finset (Fin n)), IsUniform r G → Divisible r q G →
      MinCodegree r G (max (fracThreshold r q + ε) (1 - c / (q.choose (r - 1) : ℝ)) * n) →
      Decomposable r q G

/-- The Glock–Kühn–Osthus conjecture for uniformity `r`, as stated in arXiv:2510.07225,
Conjecture 1.1. -/
def GlockKuhnOsthus (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, r < q → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Finset (Finset (Fin n)), IsUniform r G → Divisible r q G →
      MinCodegree r G ((1 - C / (q : ℝ) ^ (r - 1)) * n) → Decomposable r q G

/-- **Theorem 1.2.** The conjecture follows from Theorem 1.6 of Henderson and Postle. -/
theorem glock_kuhn_osthus {r : ℕ} (hr : 3 ≤ r) (hHP : HendersonPostle r) :
    GlockKuhnOsthus r := by
  obtain ⟨c₁, hc₁, H⟩ := hHP
  have hc := explicitConstant_pos (r := r) (by omega)
  refine ⟨min (explicitConstant r / 2) c₁, lt_min (by positivity) hc₁, fun q hqr => ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqp : (0 : ℝ) < (q : ℝ) ^ (r - 1) := by positivity
  obtain ⟨n₀, h⟩ := H q hqr (explicitConstant r / 2 / (q : ℝ) ^ (r - 1)) (by positivity)
  refine ⟨n₀, fun n hn G hG hdiv hd => h n hn G hG hdiv fun S hS => le_trans ?_ (hd S hS)⟩
  refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (Nat.cast_nonneg n)
  · have h1 := fracThreshold_le (q := q) (r := r) (by omega) hqr
    have h2 : min (explicitConstant r / 2) c₁ / (q : ℝ) ^ (r - 1)
        ≤ explicitConstant r / 2 / (q : ℝ) ^ (r - 1) := by gcongr; exact min_le_left _ _
    have h3 : explicitConstant r / (q : ℝ) ^ (r - 1)
        = explicitConstant r / 2 / (q : ℝ) ^ (r - 1)
          + explicitConstant r / 2 / (q : ℝ) ^ (r - 1) := by ring
    linarith
  · have h1 : (0 : ℝ) < q.choose (r - 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (q.choose (r - 1) : ℝ) ≤ (q : ℝ) ^ (r - 1) := by
      exact_mod_cast Nat.choose_le_pow q (r - 1)
    have h3 : min (explicitConstant r / 2) c₁ / (q : ℝ) ^ (r - 1)
        ≤ c₁ / (q.choose (r - 1) : ℝ) := by
      gcongr
      exact min_le_right _ _
    linarith

/-- An `(n, q, r)`-Steiner system: `q`-sets covering each `r`-set exactly once. -/
def IsSteiner (n q r : ℕ) (D : Finset (Finset (Fin n))) : Prop :=
  (∀ Q ∈ D, #Q = q) ∧ ∀ e : Finset (Fin n), #e = r → ∃! Q, Q ∈ D ∧ e ⊆ Q

/-- A partial `(n, q, r)`-Steiner system: `q`-sets covering each `r`-set at most once. -/
def IsPartialSteiner (n q r : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ Q ∈ P, #Q = q) ∧ ∀ e : Finset (Fin n), #e = r →
    ∀ Q ∈ P, ∀ Q' ∈ P, e ⊆ Q → e ⊆ Q' → Q = Q'

/-- The divisibility conditions for an `(n, q, r)`-Steiner system. -/
def Admissible (n q r : ℕ) : Prop := ∀ i < r, (q - i).choose (r - i) ∣ (n - i).choose (r - i)

/-- The `r`-sets not covered by `P`. -/
def uncovered (n r : ℕ) (P : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  {e | #e = r ∧ ∀ Q ∈ P, ¬ e ⊆ Q}

theorem mem_uncovered {n r : ℕ} {P : Finset (Finset (Fin n))} {e : Finset (Fin n)} :
    e ∈ uncovered n r P ↔ #e = r ∧ ∀ Q ∈ P, ¬ e ⊆ Q := by simp [uncovered]

/-- Counting the uncovered `r`-sets above `S`. -/
theorem degree_uncovered {n q r : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsPartialSteiner n q r P) {S : Finset (Fin n)} (hS : #S ≤ r) :
    degree (uncovered n r P) S + degree P S * (q - #S).choose (r - #S)
      = (n - #S).choose (r - #S) := by
  classical
  have h1 : #({Q ∈ P | S ⊆ Q}.biUnion fun Q => {e ∈ Q.powersetCard r | S ⊆ e})
      = degree P S * (q - #S).choose (r - #S) := by
    rw [card_biUnion, sum_congr rfl fun Q hQ => ?_, sum_const, smul_eq_mul, degree]
    · obtain ⟨a, b⟩ := mem_filter.mp hQ
      rw [card_between b hS, hP.1 Q a]
    · intro Q hQ Q' hQ' hne
      rw [Function.onFun, disjoint_left]
      intro e he he'
      obtain ⟨a, b⟩ := mem_powersetCard.mp (mem_filter.mp he).1
      exact hne (hP.2 e b Q (mem_filter.mp hQ).1 Q' (mem_filter.mp hQ').1 a
        (mem_powersetCard.mp (mem_filter.mp he').1).1)
  have h2 := card_between (subset_univ S) hS
  rw [card_univ, Fintype.card_fin] at h2
  rw [← h1, ← h2, degree, ← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_filter, mem_uncovered, mem_biUnion, mem_powersetCard, subset_univ,
      true_and]
    constructor
    · rintro (⟨⟨a, -⟩, b⟩ | ⟨Q, -, ⟨-, a⟩, b⟩) <;> exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      by_cases h : ∀ Q ∈ P, ¬ e ⊆ Q
      · exact Or.inl ⟨⟨a, h⟩, b⟩
      · push Not at h
        obtain ⟨Q, c, d⟩ := h
        exact Or.inr ⟨Q, ⟨c, b.trans d⟩, ⟨d, a⟩, b⟩
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨Q, hQ, h⟩ := mem_biUnion.mp he'
    exact (mem_uncovered.mp (mem_filter.mp he).1).2 Q (mem_filter.mp hQ).1
      (mem_powersetCard.mp (mem_filter.mp h).1).1

/-- **Corollary 1.3.** Sparse partial Steiner systems extend, given Theorem 1.6 of Henderson and
Postle. The density allowed on each `(r-1)`-set is `C' n / q^r` blocks. -/
theorem steiner_completion {r : ℕ} (hr : 3 ≤ r) (hHP : HendersonPostle r) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ q : ℕ, r < q → ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n q r →
      ∀ P : Finset (Finset (Fin n)), IsPartialSteiner n q r P →
        (∀ S : Finset (Fin n), #S = r - 1 → (degree P S : ℝ) ≤ C' * n / (q : ℝ) ^ r) →
        ∃ D, P ⊆ D ∧ IsSteiner n q r D := by
  classical
  obtain ⟨C, hC, H⟩ := glock_kuhn_osthus hr hHP
  refine ⟨C / 2, by positivity, fun q hqr => ?_⟩
  obtain ⟨n₁, h⟩ := H q hqr
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqp : (0 : ℝ) < (q : ℝ) ^ (r - 1) := by positivity
  refine ⟨max (max n₁ r) ⌈(r : ℝ) * (q : ℝ) ^ (r - 1) / (C / 2)⌉₊,
    fun n hn hadm P hP hdeg => ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnr : r ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnC : (r : ℝ) ≤ C / 2 * n / (q : ℝ) ^ (r - 1) := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr ((le_max_right _ _).trans hn))
    rw [div_le_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hqp]; linarith
  obtain ⟨D, hD1, hD2⟩ := h n hn₁ (uncovered n r P) (fun e he => (mem_uncovered.mp he).1)
    (fun S hS => by
      have h1 := degree_uncovered hP hS.le
      have h2 := hadm _ hS
      rw [← h1] at h2
      exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp h2)
    (fun S hS => by
      have h1 := degree_uncovered hP (S := S) (by omega)
      rw [hS, show r - (r - 1) = 1 by omega, Nat.choose_one_right, Nat.choose_one_right] at h1
      have h2 : (degree (uncovered n r P) S : ℝ) + degree P S * ((q : ℝ) - (r - 1))
          = n - (r - 1) := by
        have := congrArg (Nat.cast (R := ℝ)) h1
        push_cast [Nat.cast_sub (show r - 1 ≤ q by omega), Nat.cast_sub (show r - 1 ≤ n by omega),
          Nat.cast_sub (show 1 ≤ r by omega)] at this
        exact this
      have hr1 : (3 : ℝ) ≤ r := by exact_mod_cast hr
      have h3 : (degree P S : ℝ) * ((q : ℝ) - (r - 1)) ≤ C / 2 * n / (q : ℝ) ^ (r - 1) := by
        calc (degree P S : ℝ) * ((q : ℝ) - (r - 1)) ≤ degree P S * q := by gcongr; linarith
          _ ≤ C / 2 * n / (q : ℝ) ^ r * q := by gcongr; exact hdeg S hS
          _ = C / 2 * n / (q : ℝ) ^ (r - 1) := by
              conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
              field_simp
      have h4 : (1 - C / (q : ℝ) ^ (r - 1)) * n
          = n - (C / 2 * n / (q : ℝ) ^ (r - 1) + C / 2 * n / (q : ℝ) ^ (r - 1)) := by ring
      rw [h4]; linarith)
  refine ⟨P ∪ D, subset_union_left, fun Q hQ => ?_, fun e he => ?_⟩
  · exact (mem_union.mp hQ).elim (hP.1 Q) fun h => (hD1 Q h).1
  · by_cases hc : ∀ Q ∈ P, ¬ e ⊆ Q
    · obtain ⟨Q, ⟨h1, h2⟩, h3⟩ := hD2 e (mem_uncovered.mpr ⟨he, hc⟩)
      refine ⟨Q, ⟨mem_union_right _ h1, h2⟩, fun Q' ⟨h4, h5⟩ => ?_⟩
      exact (mem_union.mp h4).elim (fun h => absurd h5 (hc Q' h)) fun h => h3 Q' ⟨h, h5⟩
    · push Not at hc
      obtain ⟨Q, h1, h2⟩ := hc
      refine ⟨Q, ⟨mem_union_left _ h1, h2⟩, fun Q' ⟨h4, h5⟩ => ?_⟩
      rcases mem_union.mp h4 with h | h
      · exact hP.2 e he Q' h Q h1 h5 h2
      · exact absurd h2 ((mem_uncovered.mp ((hD1 Q' h).2 e h5 he)).2 Q h1)

end OptimalExponent
