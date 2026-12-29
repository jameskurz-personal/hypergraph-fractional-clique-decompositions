module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.Fractional

/-!
# The fractional decomposition threshold
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

/-- The explicit constant `c(r) = (r-1)! / (16 (12r)^(r-1))`. -/
def explicitConstant (r : ℕ) : ℝ := ((r - 1).factorial : ℝ) / (16 * (12 * r) ^ (r - 1))

theorem explicitConstant_pos {r : ℕ} (hr : 1 ≤ r) : 0 < explicitConstant r := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  have h : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold explicitConstant; positivity

/-- The fractional `K_q^(r)`-decomposition threshold: the infimum of all real `c` for which every
`r`-graph with minimum codegree at least `c n` has a fractional `K_q^(r)`-decomposition. -/
def fracThreshold (r q : ℕ) : ℝ :=
  sInf {c : ℝ | ∀ (n : ℕ) (G : Finset (Finset (Fin n))), IsUniform r G →
    MinCodegree r G (c * n) → FracDecomposable r q G}

theorem constant_le {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) :
    explicitConstant r / (q : ℝ) ^ (r - 1)
      ≤ 1 / (16 * ((12 * r * q - 1).choose (r - 1) : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hf : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hN : r ≤ 12 * r * q := by nlinarith
  have hC : (0 : ℝ) < ((12 * r * q - 1).choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h1 : ((12 * r * q - 1).choose (r - 1) : ℝ)
      ≤ (12 * r * q : ℝ) ^ (r - 1) / (r - 1).factorial := by
    refine (Nat.choose_le_pow_div _ _).trans ?_
    gcongr
    have : ((12 * r * q - 1 : ℕ) : ℝ) ≤ ((12 * r * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    simpa using this
  rw [le_div_iff₀ hf] at h1
  rw [explicitConstant, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_assoc (16 : ℝ), ← mul_pow]
  linarith

/-- **Theorem 1.1, explicit form.** -/
theorem fractional_explicit {q r n : ℕ} (hr : 2 ≤ r) (hqr : r < q)
    {G : Finset (Finset (Fin n))} (hG : IsUniform r G)
    (hd : MinCodegree r G ((1 - explicitConstant r / (q : ℝ) ^ (r - 1)) * n)) :
    FracDecomposable r q G :=
  fractional hr hqr (constant_le hr hqr) hG (by rwa [Fintype.card_fin])

/-- Every admissible `c` is nonnegative, witnessed by a single edge on `r` vertices. -/
theorem threshold_nonneg_of_mem {q r : ℕ} (hqr : r < q) {c : ℝ}
    (h : ∀ (n : ℕ) (G : Finset (Finset (Fin n))), IsUniform r G →
      MinCodegree r G (c * n) → FracDecomposable r q G) : 0 ≤ c := by
  by_contra hc
  obtain ⟨w, -, h2, h3⟩ := h r {univ} (fun e he => by rw [mem_singleton.mp he]; simp)
    (fun S _ => (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _))
  have h4 := h3 univ (mem_singleton_self _)
  rw [sum_eq_zero] at h4
  · exact zero_ne_one h4
  · intro Q _
    refine h2 Q fun hQ => ?_
    have := card_le_univ Q
    rw [hQ.1, Fintype.card_fin] at this; omega

/-- **Theorem 1.1, threshold form**: `δ*(K_q^(r)) ≤ 1 - c(r) / q^(r-1)`. -/
theorem fracThreshold_le {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) :
    fracThreshold r q ≤ 1 - explicitConstant r / (q : ℝ) ^ (r - 1) :=
  csInf_le ⟨0, fun _ hc => threshold_nonneg_of_mem hqr hc⟩
    fun _ _ hG hd => fractional_explicit hr hqr hG hd

/-- The infimum is genuine: every density above the threshold has the decomposition property. -/
theorem fracThreshold_spec {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) {c : ℝ}
    (hc : fracThreshold r q < c) (n : ℕ) (G : Finset (Finset (Fin n))) (hG : IsUniform r G)
    (hd : MinCodegree r G (c * n)) : FracDecomposable r q G := by
  obtain ⟨c', h1, h2⟩ := exists_lt_of_csInf_lt
    ⟨_, fun _ _ hG hd => fractional_explicit hr hqr hG hd⟩ hc
  exact h1 n G hG fun S hS =>
    (mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg n)).trans (hd S hS)

end OptimalExponent
