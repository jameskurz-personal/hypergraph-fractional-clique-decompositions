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
# Lemma 4: from almost decompositions into large cliques to exact decompositions

This is Corollary 2.6 of Delcourt, Lesgourgues and Postle, arXiv:2510.07225, with a direct proof.
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

variable {V : Type*} [DecidableEq V]

/-- The number of `q`-sets between `g` and `K`. -/
theorem card_between {g K : Finset V} (h : g ⊆ K) {q : ℕ} (hq : #g ≤ q) :
    #{Q ∈ K.powersetCard q | g ⊆ Q} = (#K - #g).choose (q - #g) := by
  rw [← card_sdiff_of_subset h, ← card_powersetCard]
  refine card_nbij' (fun Q => Q \ g) (fun T => T ∪ g) ?_ ?_ ?_ ?_
  · intro Q hQ
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hQ
    simp only [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hQ.1.1 (Subset.refl _), by
      rw [card_sdiff_of_subset hQ.2, hQ.1.2]⟩
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨union_subset (hT.1.trans sdiff_subset) h, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hT.1 sdiff_disjoint), hT.2]
    omega
  · intro Q hQ
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hQ
    exact sdiff_union_of_subset hQ.2
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    exact union_sdiff_cancel_right (disjoint_of_subset_left hT.1 sdiff_disjoint)

/-- The number of `q`-sets `Q` of `K` that contain `g` and meet `f` in exactly
`|g ∩ f| + d` elements. -/
theorem card_profile {f g K : Finset V} (hf : f ⊆ K) (hg : g ⊆ K) {q d : ℕ}
    (hq : #g + d ≤ q) :
    #{Q ∈ K.powersetCard q | g ⊆ Q ∧ #(Q ∩ f) = #(g ∩ f) + d}
      = (#(f \ g)).choose d * (#(K \ (f ∪ g))).choose (q - #g - d) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun Q => (Q ∩ (f \ g), Q \ (f ∪ g))) (fun P => g ∪ P.1 ∪ P.2) ?_ ?_ ?_ ?_
  · intro Q hQ
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hQ
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hQ
    have e1 : #(Q ∩ f) = #(g ∩ f) + #(Q ∩ (f \ g)) := by
      rw [← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_inter, mem_union, mem_sdiff]
        have := @h3 x; tauto
      · rw [disjoint_left]; intro x; simp only [mem_inter, mem_sdiff]; tauto
    have e2 : #Q = #g + #(Q ∩ (f \ g)) + #(Q \ (f ∪ g)) := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_inter, mem_union, mem_sdiff]
        have := @h3 x; tauto
      · rw [disjoint_left]; intro x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
      · rw [disjoint_left]; intro x; simp only [mem_inter, mem_sdiff]; tauto
    simp only [mem_coe, mem_product, mem_powersetCard]
    exact ⟨⟨inter_subset_right, by omega⟩, sdiff_subset_sdiff h1 (Subset.refl _), by omega⟩
  · rintro ⟨B, C⟩ hP
    simp only [mem_coe, mem_product, mem_powersetCard] at hP
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hP
    have d1 : Disjoint g B := by
      rw [disjoint_left]; intro x hx hB; exact (mem_sdiff.mp (h1 hB)).2 hx
    have d2 : Disjoint (g ∪ B) C := by
      rw [disjoint_left]; intro x hx hC
      have := (mem_sdiff.mp (h3 hC)).2
      rcases mem_union.mp hx with h | h
      · exact this (mem_union_right _ h)
      · exact this (mem_union_left _ (sdiff_subset (h1 h)))
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨union_subset (union_subset hg ((h1.trans sdiff_subset).trans hf))
      (h3.trans sdiff_subset), ?_⟩, subset_union_left.trans subset_union_left, ?_⟩
    · rw [card_union_of_disjoint d2, card_union_of_disjoint d1]; omega
    · rw [← h2, ← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_inter, mem_union]
        have a := @h1 x; have b := @h3 x
        simp only [mem_sdiff, mem_union] at a b; tauto
      · exact disjoint_of_subset_left inter_subset_left d1
  · intro Q hQ
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hQ
    ext x; simp only [mem_inter, mem_union, mem_sdiff]
    have := @hQ.2.1 x; tauto
  · rintro ⟨B, C⟩ hP
    simp only [mem_coe, mem_product, mem_powersetCard] at hP
    have a := hP.1.1; have b := hP.2.1
    ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
      have a := @a x <;> have b := @b x <;> simp only [mem_sdiff, mem_union] at a b <;> tauto

/-- The number of `q`-sets meeting a missing edge in `i` points and containing a fixed `r`-set
that meets it in `t` points, inside a set of size `m`. -/
def profile (m q r t i : ℕ) : ℕ :=
  if t ≤ i ∧ i - t ≤ q - r then (r - t).choose (i - t) * (m + t - 2 * r).choose (q - r - (i - t))
  else 0

theorem card_eq_profile {f g K : Finset V} (hf : f ⊆ K) (hg : g ⊆ K) {q r : ℕ} (hqr : r ≤ q)
    (hfr : #f = r) (hgr : #g = r) (i : ℕ) :
    #{Q ∈ K.powersetCard q | g ⊆ Q ∧ #(Q ∩ f) = i} = profile #K q r #(g ∩ f) i := by
  have hle : #(g ∩ f) ≤ r := (card_le_card inter_subset_left).trans_eq hgr
  unfold profile
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [card_profile hf hg (by omega)]
    have e1 : #(f \ g) = r - #(g ∩ f) := by rw [card_sdiff, hfr]
    have e2 : #(K \ (f ∪ g)) = #K + #(g ∩ f) - 2 * r := by
      rw [card_sdiff_of_subset (union_subset hf hg)]
      have := card_union_add_card_inter f g
      rw [inter_comm] at this; omega
    rw [e1, e2, hgr]
    congr 2 <;> omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro Q hQ ⟨h1, h2⟩
    obtain ⟨-, h3⟩ := mem_powersetCard.mp hQ
    refine h ⟨h2 ▸ card_le_card (inter_subset_inter_right h1), ?_⟩
    have a : #(Q ∩ f) ≤ #(g ∩ f) + #(Q \ g) := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    rw [card_sdiff_of_subset h1] at a
    omega

/-- Moving one point of `g` into `f` does not decrease the count. -/
theorem profile_mono {q r t i : ℕ} (hr : 2 ≤ r) (hqr : r < q) (hti : t < i) (hir : i < r) :
    profile (r * q) q r t i ≤ profile (r * q) q r (t + 1) i := by
  unfold profile
  split_ifs with h1 h2 h2
  · obtain ⟨d, rfl⟩ : ∃ d, i = t + 1 + d := ⟨i - (t + 1), by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, r = t + 1 + a := ⟨r - (t + 1), by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, q = r + (d + 1) + c := ⟨q - r - (d + 1), by omega⟩
    have hrq : 2 * r ≤ r * q := by nlinarith
    obtain ⟨m, hm⟩ : ∃ m, r * q = 2 * r + m := ⟨r * q - 2 * r, by omega⟩
    have x1 : r - t = a + 1 := by omega
    have x2 : t + 1 + d - t = d + 1 := by omega
    have x3 : r * q + t - 2 * r = m + t := by omega
    have x4 : q - r - (d + 1) = c := by omega
    have x5 : r - (t + 1) = a := by omega
    have x6 : t + 1 + d - (t + 1) = d := by omega
    have x7 : r * q + (t + 1) - 2 * r = m + t + 1 := by omega
    have x8 : q - r - d = c + 1 := by omega
    rw [x1, x2, x3, x4, x5, x6, x7, x8]
    have y1 := Nat.add_one_mul_choose_eq a d
    have y2 := Nat.add_one_mul_choose_eq (m + t) c
    -- the ratio of the two products is at most one
    have key : (a + 1) * (c + 1) ≤ (d + 1) * (m + t + 1) := by
      have z1 : (a + 1) * (c + 1) ≤ r * (c + 1) := Nat.mul_le_mul_right _ (by omega)
      have z2 : r * (c + 1) ≤ m := by
        have : r * q = r * r + r * (d + 1) + r * c := by rw [hc]; ring
        nlinarith
      nlinarith
    have pos : 0 < (d + 1) * (m + t + 1) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ pos
    calc (d + 1) * (m + t + 1) * ((a + 1).choose (d + 1) * (m + t).choose c)
        = ((a + 1).choose (d + 1) * (d + 1)) * ((m + t + 1) * (m + t).choose c) := by ring
      _ = ((a + 1) * (c + 1)) * (a.choose d * (m + t + 1).choose (c + 1)) := by
          rw [← y1, y2]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ key
  · exact absurd ⟨by omega, by omega⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Solving a triangular system with nonnegative solution. -/
theorem triangular_solve (A : ℕ → ℕ → ℝ) (r : ℕ) (h0 : ∀ t i, 0 ≤ A t i)
    (hd : ∀ t < r, 0 < A t t) (hm : ∀ t i, t < i → i < r → A t i ≤ A (t + 1) i)
    (hz : ∀ t i, i < t → A t i = 0) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ t < r, ∑ i ∈ range r, A t i * w i = 1 := by
  suffices H : ∀ k ≤ r, ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i < r - k, w i = 0) ∧
      ∀ t < r, r - k ≤ t → ∑ i ∈ range r, A t i * w i = 1 by
    obtain ⟨w, h1, -, h3⟩ := H r le_rfl
    exact ⟨w, h1, fun t ht => h3 t ht (by omega)⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨0, by simp, by simp, fun t h1 h2 => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨w, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨t, ht⟩ : ∃ t, r - k = t + 1 := ⟨r - k - 1, by omega⟩
    have ht' : r - (k + 1) = t := by omega
    rw [ht] at h2 h3
    rw [ht']
    have htr : t < r := by omega
    set s := ∑ i ∈ range r, A t i * w i with hs
    have hs1 : s ≤ 1 := by
      by_cases hlast : t + 1 < r
      · rw [← h3 (t + 1) hlast le_rfl]
        refine sum_le_sum fun i hi => ?_
        rcases Nat.lt_or_ge t i with hti | hti
        · exact mul_le_mul_of_nonneg_right (hm t i hti (mem_range.mp hi)) (h1 i)
        · rw [h2 i (by omega)]; simp
      · rw [hs, sum_eq_zero]
        · exact zero_le_one
        · intro i hi
          rw [h2 i (by have := mem_range.mp hi; omega), mul_zero]
    have hupd : ∀ u, ∑ i ∈ range r, A u i * Function.update w t ((1 - s) / A t t) i
        = A u t * ((1 - s) / A t t) + ∑ i ∈ range r, A u i * w i := by
      intro u
      rw [← add_sum_erase _ _ (mem_range.mpr htr), ← add_sum_erase _ _ (mem_range.mpr htr),
        Function.update_self, h2 t (by omega), mul_zero, zero_add]
      congr 1
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    refine ⟨Function.update w t ((1 - s) / A t t), fun i => ?_, fun i hi => ?_, fun u hu htu => ?_⟩
    · rcases eq_or_ne i t with rfl | hi
      · rw [Function.update_self]; exact div_nonneg (by linarith) (h0 _ _)
      · rw [Function.update_of_ne hi]; exact h1 i
    · rw [Function.update_of_ne (by omega)]; exact h2 i (by omega)
    · rw [hupd]
      rcases eq_or_lt_of_le htu with rfl | hlt
      · rw [mul_div_cancel₀ _ (hd _ htr).ne', ← hs]; ring
      · rw [hz u t hlt, zero_mul, zero_add]; exact h3 u hu hlt

/-- **Lemma 4(a).** A complete `r`-graph on `rq` vertices with one edge `f` removed has a
fractional `K_q`-decomposition. -/
theorem missing_edge {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) {K f : Finset V} (hK : #K = r * q)
    (hf : f ⊆ K) (hfr : #f = r) :
    ∃ u : Finset V → ℝ, (∀ Q, 0 ≤ u Q) ∧ ∀ g ⊆ K, #g = r →
      ∑ Q ∈ K.powersetCard q with g ⊆ Q, u Q = if g = f then 0 else 1 := by
  obtain ⟨w, hw0, hw⟩ := triangular_solve (fun t i => (profile (r * q) q r t i : ℝ)) r
    (fun _ _ => Nat.cast_nonneg _)
    (fun t ht => by
      have h2 : 2 * r ≤ r * q := by nlinarith
      have : 0 < profile (r * q) q r t t := by
        unfold profile
        rw [ite_eq_left ⟨le_rfl, by omega⟩]
        refine Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos ?_)
        have : r * r + r ≤ r * q := by nlinarith
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hqr
        have : 2 * r + c + 1 ≤ r * (r + c + 1) := by nlinarith
        omega
      exact_mod_cast this)
    (fun t i h1 h2 => by exact_mod_cast profile_mono hr hqr h1 h2)
    (fun t i h => by simp [profile, not_le.mpr h])
  refine ⟨fun Q => if #(Q ∩ f) < r then w #(Q ∩ f) else 0, fun Q => ?_, fun g hg hgr => ?_⟩
  · dsimp only; split_ifs
    · exact hw0 _
    · exact le_rfl
  split_ifs with hgf
  · subst hgf
    refine sum_eq_zero fun Q hQ => ?_
    rw [inter_eq_right.mpr (mem_filter.mp hQ).2, hfr, ite_eq_right (lt_irrefl _)]
  · have ht : #(g ∩ f) < r := by
      rw [← hgr]
      refine card_lt_card (ssubset_of_subset_of_ne inter_subset_left fun h => hgf ?_)
      exact eq_of_subset_of_card_le (inter_eq_left.mp h) (by omega)
    rw [← hw _ ht]
    simp only
    rw [← sum_filter, filter_filter,
      ← sum_fiberwise_of_maps_to (t := range r) (g := fun Q => #(Q ∩ f))
        (fun Q hQ => mem_range.mpr (mem_filter.mp hQ).2.2)]
    refine sum_congr rfl fun i hi => ?_
    rw [← hK, ← card_eq_profile hf hg hqr.le hfr hgr i, ← nsmul_eq_mul, ← sum_const,
      filter_filter]
    refine sum_congr ?_ fun Q hQ => by rw [(mem_filter.mp hQ).2.2]
    ext Q
    simp only [mem_filter]
    have := mem_range.mp hi
    constructor
    · rintro ⟨h1, ⟨h2, -⟩, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨h2, h3 ▸ this⟩, h3⟩

/-- **Lemma 4(b).** Every vector of edge loads in `[1-η, 1]`, with `η = 1 / C(rq, r)`, is realised
by nonnegative clique weights on the complete `r`-graph with `rq` vertices. -/
theorem realise_loads {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) {K : Finset V} (hK : #K = r * q)
    (φ : Finset V → ℝ) (h1 : ∀ g ⊆ K, #g = r → 1 - ((r * q).choose r : ℝ)⁻¹ ≤ φ g)
    (h2 : ∀ g ⊆ K, #g = r → φ g ≤ 1) :
    ∃ u : Finset V → ℝ, (∀ Q, 0 ≤ u Q) ∧ ∀ g ⊆ K, #g = r →
      ∑ Q ∈ K.powersetCard q with g ⊆ Q, u Q = φ g := by
  classical
  have hrq : r * 1 ≤ r * q := Nat.mul_le_mul_left _ (by omega)
  have hqrq : 2 * q ≤ r * q := Nat.mul_le_mul_right _ hr
  set C : ℝ := ((r * q).choose r : ℝ) with hC
  have hC0 : 0 < C := by
    rw [hC]; exact_mod_cast Nat.choose_pos (by omega)
  set B : ℝ := ((r * q - r).choose (q - r) : ℝ) with hB
  have hB0 : 0 < B := by
    rw [hB]; exact_mod_cast Nat.choose_pos (by omega)
  choose! u hu0 hu using fun f (h : f ⊆ K ∧ #f = r) => missing_edge hr hqr hK h.1 h.2
  -- the mixing parameter
  let l : Finset V → ℝ := fun f => 1 - C * (1 - φ f)
  have hl0 : ∀ f ∈ K.powersetCard r, 0 ≤ l f := fun f hf => by
    obtain ⟨a, b⟩ := mem_powersetCard.mp hf
    have := mul_le_mul_of_nonneg_left (h1 f a b) hC0.le
    rw [mul_sub, mul_inv_cancel₀ hC0.ne'] at this
    simp only [l]; nlinarith
  have hl1 : ∀ f ∈ K.powersetCard r, 0 ≤ 1 - l f := fun f hf => by
    obtain ⟨a, b⟩ := mem_powersetCard.mp hf
    have := mul_nonneg hC0.le (sub_nonneg.mpr (h2 f a b))
    simp only [l]; linarith
  refine ⟨fun Q => C⁻¹ * ∑ f ∈ K.powersetCard r, (l f * B⁻¹ + (1 - l f) * u f Q),
    fun Q => ?_, fun g hg hgr => ?_⟩
  · refine mul_nonneg (by positivity) (sum_nonneg fun f hf => ?_)
    exact add_nonneg (mul_nonneg (hl0 f hf) (by positivity))
      (mul_nonneg (hl1 f hf) (hu0 f (mem_powersetCard.mp hf) Q))
  · have hgm : g ∈ K.powersetCard r := mem_powersetCard.mpr ⟨hg, hgr⟩
    rw [← mul_sum, sum_comm]
    have e1 : ∀ f ∈ K.powersetCard r,
        ∑ Q ∈ K.powersetCard q with g ⊆ Q, (l f * B⁻¹ + (1 - l f) * u f Q)
          = 1 - if g = f then 1 - l f else 0 := by
      intro f hf
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hu f (mem_powersetCard.mp hf) g hg hgr, sum_const,
        card_between hg (by omega), hgr, hK, nsmul_eq_mul, ← hB]
      have : l f * (B * B⁻¹) = l f := by rw [mul_inv_cancel₀ hB0.ne', mul_one]
      rw [this]
      split_ifs <;> ring
    rw [sum_congr rfl e1, sum_sub_distrib, sum_ite_eq, ite_eq_left hgm, sum_const,
      card_powersetCard, hK, nsmul_eq_mul, ← hC]
    simp only [l]
    field_simp
    ring

end OptimalExponent
