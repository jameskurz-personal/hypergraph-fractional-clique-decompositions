module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The size estimate at `N = 12rq`
-/

@[expose] public section
noncomputable section
namespace OptimalExponent

/-- `C(rq, r) ≤ exp (r + rq/e)`. -/
theorem choose_le_exp (q r : ℕ) :
    ((r * q).choose r : ℝ) ≤ Real.exp (r + r * q * Real.exp (-1)) := by
  have h1 : ((r * q).choose r : ℝ) ≤ ((r * q : ℕ) : ℝ) ^ r / r.factorial :=
    Nat.choose_le_pow_div r (r * q)
  have h2 : (r : ℝ) ^ r / r.factorial ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp r (Nat.cast_nonneg r) r
  have h3 : (q : ℝ) ≤ Real.exp (q * Real.exp (-1)) := by
    have a := Real.add_one_le_exp (q * Real.exp (-1) - 1)
    rw [sub_add_cancel, sub_eq_add_neg, Real.exp_add] at a
    exact le_of_mul_le_mul_right a (Real.exp_pos _)
  calc ((r * q).choose r : ℝ) ≤ ((r * q : ℕ) : ℝ) ^ r / r.factorial := h1
    _ = (r : ℝ) ^ r / r.factorial * (q : ℝ) ^ r := by push_cast; rw [mul_pow]; ring
    _ ≤ Real.exp r * Real.exp (q * Real.exp (-1)) ^ r := by gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- The tail bound of Lemma 3 at `θ = 1/4`, `z = 1/e`, `ρ = ε = 1/16`, `h = rq`, `N = 12rq` is at
most `1 / C(rq, r)`. -/
theorem size_estimate {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) :
    Real.exp (-1) ^ ((r : ℤ) - (r * q : ℕ) + 1) *
      Real.exp (-(1 / 4 * (1 - Real.exp (-1)) * (1 - 1 / 16) * (1 - 2 * (1 / 16)) *
        ((12 * r * q : ℕ) - r))) ≤ ((r * q).choose r : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < (r * q).choose r := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right r (by omega))
  have he : Real.exp (-1) < 0.3679 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    refine lt_trans ?_ this; norm_num
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hr1 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm : (r : ℝ) ≤ r * q := by nlinarith
  have hm0 : (0 : ℝ) < r * q := by nlinarith
  refine le_trans ?_ (inv_anti₀ hpos (choose_le_exp q r))
  rw [← Real.exp_intCast_mul, ← Real.exp_add, ← Real.exp_neg]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  set x : ℝ := (r : ℝ) * q with hx
  have hN : 11 * x ≤ 12 * (r : ℝ) * q - r := by rw [hx]; linarith
  have h1 : (0.1296 : ℝ) ≤ 1 / 4 * (1 - Real.exp (-1)) * (1 - 1 / 16) * (1 - 2 * (1 / 16)) := by
    nlinarith
  have h2 : 0.1296 * (11 * x) ≤ 1 / 4 * (1 - Real.exp (-1)) * (1 - 1 / 16) * (1 - 2 * (1 / 16)) *
      (12 * (r : ℝ) * q - r) := by gcongr
  have h3 : x * Real.exp (-1) ≤ x * 0.3679 := by gcongr
  linarith

end OptimalExponent
