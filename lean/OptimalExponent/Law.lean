module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.KeyLemma

/-!
# Lemmas 2 and 3: the random clean transversal and its size
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α] [Fintype ι]
  {F : Finset (Finset (ι × α))} {p ε : ℝ}

/-- The mass of the partial transversal `S` in the random clean transversal. -/
def law (F : Finset (Finset (ι × α))) (p : ℝ) (S : Finset (ι × α)) : ℝ :=
  p ^ #S * Z F p S (univ \ supp S)

theorem law_nonneg (hp : 0 ≤ p) (hpn : 4 * p ≤ (Fintype.card α : ℝ)⁻¹) (hH : Hyp F ε)
    (hε : ε ≤ 1 / 2) {S : Finset (ι × α)} (hS : IsPT S) : 0 ≤ law F p S :=
  mul_nonneg (pow_nonneg hp _)
    ((key_lemma hp hpn hH hε _).nonneg F (Subset.refl _) S hS disjoint_sdiff)

theorem law_of_not_clean {S : Finset (ι × α)} (h : ¬ Clean F S) : law F p S = 0 := by
  rw [law, Z_of_not_clean h, mul_zero]

/-- The partition function off the support of `S`, as a sum over transversals containing `S`. -/
theorem Z_eq_superset (F : Finset (Finset (ι × α))) (p : ℝ) {S : Finset (ι × α)}
    (hS : IsPT S) : Z F p S (univ \ supp S)
      = ∑ R ∈ pts univ with S ⊆ R, if Clean F R then (-p) ^ #(R \ S) else 0 := by
  rw [Z, ← sum_pts_superset (mem_pts.mpr ⟨subset_univ _, hS⟩)
    (fun T => if Clean F (S ∪ T) then (-p) ^ #T else 0)]
  refine sum_congr rfl fun R hR => ?_
  rw [union_sdiff_of_subset (mem_filter.mp hR).2]

/-- Generating function of the size of the random transversal above `g`. -/
theorem law_moment (F : Finset (Finset (ι × α))) (p z : ℝ) {g : Finset (ι × α)} (hg : IsPT g) :
    ∑ S ∈ pts univ with g ⊆ S, z ^ #(S \ g) * law F p S
      = p ^ #g * Z F ((1 - z) * p) g (univ \ supp g) := by
  have e1 : ∀ S ∈ (pts univ).filter (g ⊆ ·), z ^ #(S \ g) * law F p S
      = ∑ R ∈ pts univ with S ⊆ R,
        if Clean F R then z ^ #(S \ g) * (p ^ #S * (-p) ^ #(R \ S)) else 0 := by
    intro S hS
    rw [law, Z_eq_superset F p (mem_pts.mp (mem_filter.mp hS).1).2, mul_sum, mul_sum]
    refine sum_congr rfl fun R _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl e1, Z_eq_superset F _ hg, mul_sum,
    sum_comm' (t' := (pts univ).filter (g ⊆ ·)) (s' := fun R => R.powerset.filter (g ⊆ ·))]
  · refine sum_congr rfl fun R hR => ?_
    have hgR := (mem_filter.mp hR).2
    split_ifs with hc
    · have e2 : ∑ S ∈ R.powerset with g ⊆ S, z ^ #(S \ g) * (p ^ #S * (-p) ^ #(R \ S))
          = ∑ A ∈ (R \ g).powerset, p ^ #g * ((z * p) ^ #A * (-p) ^ (#(R \ g) - #A)) := by
        refine sum_nbij' (fun S => S \ g) (fun A => A ∪ g) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          exact mem_powerset.mpr (sdiff_subset_sdiff
            (mem_powerset.mp (mem_filter.mp hS).1) (Subset.refl _))
        · intro A hA
          exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
            ((mem_powerset.mp hA).trans sdiff_subset) hgR), subset_union_right⟩
        · intro S hS; exact sdiff_union_of_subset (mem_filter.mp hS).2
        · intro A hA
          exact union_sdiff_cancel_right
            (disjoint_of_subset_left (mem_powerset.mp hA) sdiff_disjoint)
        · intro S hS
          obtain ⟨h1, h2⟩ := mem_filter.mp hS
          have h1 := mem_powerset.mp h1
          have c1 := card_sdiff_add_card_eq_card h2
          have c2 : #(R \ S) = #(R \ g) - #(S \ g) := by
            rw [card_sdiff_of_subset h1, card_sdiff_of_subset hgR, card_sdiff_of_subset h2]
            have := card_le_card h2; omega
          rw [c2, ← c1, pow_add, mul_pow]; ring
      rw [e2, ← mul_sum, sum_pow_mul_eq_add_pow]
      congr 2; ring
    · simp
  · intro S R
    simp only [mem_filter, mem_powerset, mem_pts, subset_univ, true_and]
    exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1, h.1.2.trans h.2.2⟩,
      fun h => ⟨⟨h.2.1.mono h.1.1, h.1.2⟩, h.2.1, h.1.1⟩⟩

/-- **Lemma 2**, inclusion probabilities. -/
theorem law_superset (F : Finset (Finset (ι × α))) (p : ℝ) {T : Finset (ι × α)} (hT : IsPT T) :
    ∑ S ∈ pts univ with T ⊆ S, law F p S = if Clean F T then p ^ #T else 0 := by
  have h := law_moment F p 1 hT
  simp only [one_pow, one_mul, sub_self, zero_mul] at h
  rw [h, Z, sum_eq_single_of_mem ∅ (mem_pts.mpr ⟨empty_subset _, isPT_empty⟩)]
  · simp
  · intro S _ hS
    simp [hS]

/-- **Lemma 2.** There is a probability law on partial transversals that contains each clean `T`
with probability `p ^ |T|` and never contains an unclean `T`. -/
theorem exists_law (hF : ∅ ∉ F) (hp : 0 ≤ p) (hpn : 4 * p ≤ (Fintype.card α : ℝ)⁻¹)
    (hH : Hyp F (1 / 2)) :
    ∃ ν : Finset (ι × α) → ℝ, (∀ S, 0 ≤ ν S) ∧ (∀ S, ν S ≠ 0 → IsPT S) ∧ ∑ S, ν S = 1 ∧
      ∀ T, IsPT T → ∑ S with T ⊆ S, ν S = if Clean F T then p ^ #T else 0 := by
  have key : ∀ T, IsPT T → ∑ S with T ⊆ S, (if IsPT S then law F p S else 0)
      = if Clean F T then p ^ #T else 0 := by
    intro T hT
    rw [← law_superset F p hT, ← sum_filter, filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp [mem_pts, and_comm]
  refine ⟨fun S => if IsPT S then law F p S else 0, fun S => ?_, fun S hS => ?_, ?_, key⟩
  · dsimp only
    split_ifs with h
    · exact law_nonneg hp hpn hH le_rfl h
    · exact le_rfl
  · by_contra h; exact hS (ite_eq_right h)
  · have := key ∅ isPT_empty
    have hc : Clean F ∅ := fun e he h => hF (subset_empty.mp h ▸ he)
    simpa [hc] using this

omit [Fintype ι] in
/-- Peeling all free parts in Lemma 3. -/
theorem peel (hp : 0 ≤ p) (hpn : 4 * p ≤ (Fintype.card α : ℝ)⁻¹) (hH : Hyp F ε)
    (hε : ε ≤ 1 / 2) {g : Finset (ι × α)} (hg : IsPT g) {ρ : ℝ}
    (hρ : ∀ i ∉ supp g, (#{y : α | ¬ Clean F (insert (i, y) g)} : ℝ) ≤ ρ * Fintype.card α)
    (U : Finset ι) (hd : Disjoint (supp g) U) :
    Z F p g U ≤ Real.exp (-(p * Fintype.card α * (1 - ρ) * (1 - 2 * ε)) * #U) := by
  set n : ℝ := (Fintype.card α : ℝ) with hn
  set δ := p * n * (1 - ρ) * (1 - 2 * ε) with hδ
  induction U using Finset.induction_on with
  | empty => rw [Z_empty]; split_ifs <;> simp
  | insert i U hi ih =>
    rw [disjoint_insert_right] at hd
    have ih := ih hd.2
    have hG := key_lemma hp hpn hH hε U
    have h0 := hG.nonneg F (Subset.refl _) g hg hd.2
    have h1 : (1 - ρ) * n * ((1 - 2 * ε) * Z F p g U) ≤ ∑ y : α, Z F p (insert (i, y) g) U := by
      have a1 : ∑ y with Clean F (insert (i, y) g), (1 - 2 * ε) * Z F p g U
          ≤ ∑ y with Clean F (insert (i, y) g), Z F p (insert (i, y) g) U := by
        refine sum_le_sum fun y hy => ?_
        have := (abs_le.mp (hG.close F (Subset.refl _) g hg hd.2 (i, y) hi hd.1
          (mem_filter.mp hy).2)).1
        linarith
      have a2 : ∑ y with Clean F (insert (i, y) g), Z F p (insert (i, y) g) U
          ≤ ∑ y : α, Z F p (insert (i, y) g) U :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ =>
          hG.nonneg F (Subset.refl _) _ (hg.insert hd.1)
            (by rw [supp_insert, disjoint_insert_left]; exact ⟨hi, hd.2⟩)
      rw [sum_const, nsmul_eq_mul] at a1
      have a3 : (#{y | Clean F (insert (i, y) g)} : ℝ)
          + #{y : α | ¬ Clean F (insert (i, y) g)} = n := by
        rw [hn]; exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset α)) _
      have a4 := hρ i hd.1
      have a5 : (1 - ρ) * n ≤ #{y | Clean F (insert (i, y) g)} := by linarith
      exact (mul_le_mul_of_nonneg_right a5 (mul_nonneg (by linarith) h0)).trans (a1.trans a2)
    have h2 := mul_le_mul_of_nonneg_left h1 hp
    have h3 : Z F p g (insert i U) ≤ (1 - δ) * Z F p g U := by
      rw [Z_insert_part F p hi]
      have : p * ((1 - ρ) * n * ((1 - 2 * ε) * Z F p g U)) = δ * Z F p g U := by rw [hδ]; ring
      linarith
    have h4 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
    calc Z F p g (insert i U) ≤ (1 - δ) * Z F p g U := h3
      _ ≤ Real.exp (-δ) * Z F p g U := mul_le_mul_of_nonneg_right h4 h0
      _ ≤ Real.exp (-δ) * Real.exp (-δ * #U) := by gcongr
      _ = _ := by
        rw [← Real.exp_add, card_insert_of_notMem hi]; congr 1; push_cast; ring

/-- **Lemma 3.** Given that `g` lies in the random transversal, small total size is unlikely. The
inequality is stated for the joint mass, so the conditional probability is the second factor. -/
theorem law_tail {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) [Nonempty α] (hH : Hyp F ε)
    (hε : ε ≤ 1 / 2) {g : Finset (ι × α)} (hg : IsPT g) {r : ℕ} (hgr : #g = r) {ρ : ℝ}
    (hρ : ∀ i ∉ supp g, (#{y : α | ¬ Clean F (insert (i, y) g)} : ℝ) ≤ ρ * Fintype.card α)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (h : ℕ) :
    ∑ S ∈ pts univ with g ⊆ S ∧ #S < h, law F (θ / Fintype.card α) S
      ≤ (θ / Fintype.card α) ^ r * (z ^ ((r : ℤ) - h + 1) *
        Real.exp (-(θ * (1 - z) * (1 - ρ) * (1 - 2 * ε) * (Fintype.card ι - r)))) := by
  set n : ℝ := (Fintype.card α : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set p := θ / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hpn : 4 * p ≤ n⁻¹ := by
    rw [hp, div_eq_mul_inv, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hz' : 0 ≤ 1 - z := by linarith
  have hp1 : 0 ≤ (1 - z) * p := mul_nonneg hz' hp0
  have hpn1 : 4 * ((1 - z) * p) ≤ n⁻¹ := by nlinarith
  have hpk := peel hp1 hpn1 hH hε hg hρ _ (disjoint_sdiff (s := supp g) (t := univ))
  have hrN : r ≤ Fintype.card ι := by
    rw [← hgr, ← hg.card_supp]; exact card_le_univ _
  have hcard : (#(univ \ supp g) : ℝ) = Fintype.card ι - r := by
    rw [card_sdiff_of_subset (subset_univ _), hg.card_supp, hgr, card_univ, Nat.cast_sub hrN]
  rw [hcard, show (1 - z) * p * n = θ * (1 - z) by rw [hp]; field_simp] at hpk
  have hmom := law_moment F p z hg
  have hzc : 0 < z ^ ((r : ℤ) - h + 1) := zpow_pos hz0 _
  -- Markov's inequality
  have hM : ∑ S ∈ pts univ with g ⊆ S ∧ #S < h, law F p S
      ≤ z ^ ((r : ℤ) - h + 1) * ∑ S ∈ pts univ with g ⊆ S, z ^ #(S \ g) * law F p S := by
    rw [mul_sum]
    calc ∑ S ∈ pts univ with g ⊆ S ∧ #S < h, law F p S
        ≤ ∑ S ∈ pts univ with g ⊆ S ∧ #S < h,
          z ^ ((r : ℤ) - h + 1) * (z ^ #(S \ g) * law F p S) := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨h1, h2, h3⟩ := mem_filter.mp hS
          have h0 : 0 ≤ law F p S := law_nonneg hp0 hpn hH hε (mem_pts.mp h1).2
          rw [← mul_assoc]
          refine le_mul_of_one_le_left h0 ?_
          rw [← zpow_natCast z, ← zpow_add₀ hz0.ne']
          refine one_le_zpow_of_nonpos₀ hz0 hz1.le ?_
          have := card_sdiff_add_card_eq_card h2
          omega
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S hS _ => ?_
          · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hS
            exact mem_filter.mpr ⟨h1, h2⟩
          · have h0 : 0 ≤ law F p S :=
              law_nonneg hp0 hpn hH hε (mem_pts.mp (mem_filter.mp hS).1).2
            positivity
  rw [hmom, hgr] at hM
  refine hM.trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpk.trans_eq ?_) hzc.le)
    (by positivity)
  congr 1; ring

end OptimalExponent
