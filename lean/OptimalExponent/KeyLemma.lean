module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.Transversal

/-!
# Lemma 1: positivity and near-insensitivity of the clean partition function
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]

/-- **Hypothesis H(ε).** For every partial transversal `M`, clean or not, and every vertex `v`
in a part that `M` misses, the forbidden sets through `v` that are compatible with `M` have
total weight at most `ε`, where `e` has weight `n ^ (-|e \ (M + v)|)`. -/
def Hyp (F : Finset (Finset (ι × α))) (ε : ℝ) : Prop :=
  ∀ M : Finset (ι × α), IsPT M → ∀ v : ι × α, v.1 ∉ supp M →
    ∑ e ∈ F with v ∈ e ∧ IsPT (M ∪ e) ∧ ¬ e ⊆ insert v M,
      ((Fintype.card α : ℝ)⁻¹) ^ #(e \ insert v M) ≤ ε

/-- The four conclusions of Lemma 1 for one set `U` of free parts, for all subfamilies. -/
structure KeyBounds (F : Finset (Finset (ι × α))) (p ε : ℝ) (U : Finset ι) : Prop where
  nonneg : ∀ F' ⊆ F, ∀ M, IsPT M → Disjoint (supp M) U → 0 ≤ Z F' p M U
  erase : ∀ F' ⊆ F, ∀ M, IsPT M → Disjoint (supp M) U → ∀ i ∈ U,
    Z F' p M (U.erase i) ≤ 2 * Z F' p M U
  add : ∀ F' ⊆ F, ∀ M, IsPT M → Disjoint (supp M) U → ∀ v : ι × α, v.1 ∉ U → v.1 ∉ supp M →
    Z F' p (insert v M) U ≤ 2 * Z F' p M U
  close : ∀ F' ⊆ F, ∀ M, IsPT M → Disjoint (supp M) U → ∀ v : ι × α, v.1 ∉ U → v.1 ∉ supp M →
    Clean F' (insert v M) → |Z F' p (insert v M) U - Z F' p M U| ≤ 2 * ε * Z F' p M U

variable {F : Finset (Finset (ι × α))} {p ε : ℝ}

/-- Members through `v` are irrelevant when `v` cannot be reached. -/
theorem Z_filter_left {F' : Finset (Finset (ι × α))} {M : Finset (ι × α)} {U : Finset ι}
    {v : ι × α} (h1 : v.1 ∉ U) (h2 : v.1 ∉ supp M) :
    Z {e ∈ F' | v ∉ e} p M U = Z F' p M U := by
  refine sum_congr rfl fun T hT => ?_
  have hv : v ∉ M ∪ T := fun h => (mem_union.mp h).elim (notMem_of_supp h2)
    (notMem_of_supp fun h' => h1 ((mem_pts.mp hT).1 h'))
  have : Clean {e ∈ F' | v ∉ e} (M ∪ T) ↔ Clean F' (M ∪ T) :=
    ⟨fun h e he hc => h e (mem_filter.mpr ⟨he, fun h' => hv (hc h')⟩) hc,
      fun h => h.anti (filter_subset _ _)⟩
  simp only [this]

/-- If no forbidden set contains `v`, adding `v` changes nothing. -/
theorem Z_insert_free {F' : Finset (Finset (ι × α))} {M : Finset (ι × α)} {U : Finset ι}
    {v : ι × α} (h : ∀ e ∈ F', v ∉ e) : Z F' p (insert v M) U = Z F' p M U := by
  refine sum_congr rfl fun T _ => ?_
  have : Clean F' (insert v M ∪ T) ↔ Clean F' (M ∪ T) := by
    rw [insert_union]
    exact forall₂_congr fun e he => not_congr (subset_insert_iff_of_notMem (h e he))
  simp only [this]

/-- Repeated use of the bound for one added vertex. -/
theorem KeyBounds.add_many {U : Finset ι} (hG : KeyBounds F p ε U) {F' : Finset (Finset (ι × α))}
    (hF : F' ⊆ F) {M : Finset (ι × α)} (hM : IsPT M) (hd : Disjoint (supp M) U)
    (f : Finset (ι × α)) (hf : IsPT f) (hfU : Disjoint (supp f) U)
    (hfM : Disjoint (supp f) (supp M)) : Z F' p (M ∪ f) U ≤ 2 ^ #f * Z F' p M U := by
  induction f using Finset.induction_on with
  | empty => simp
  | insert v f hv ih =>
    rw [supp_insert, disjoint_insert_left] at hfU hfM
    have hf' : IsPT f := hf.mono (subset_insert _ _)
    have hvf : v.1 ∉ supp f := fun h => by
      obtain ⟨y, hy⟩ := mem_supp.mp h
      have := hf _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) rfl
      exact hv (this ▸ hy)
    have h1 := hG.add F' hF (M ∪ f) (hM.union hf' hfM.2.symm)
      (by rw [supp_union]; exact disjoint_union_left.mpr ⟨hd, hfU.2⟩) v hfU.1
      (by rw [supp_union, mem_union]; exact fun h => h.elim hfM.1 hvf)
    have h2 := ih hf' hfU.2 hfM.2
    rw [union_insert, card_insert_of_notMem hv, pow_succ]
    linarith

/-- Repeated use of the bound for one removed part. -/
theorem erase_many {F' : Finset (Finset (ι × α))} {M : Finset (ι × α)} {U : Finset ι}
    (h : ∀ V ⊆ U, ∀ i ∈ V, Z F' p M (V.erase i) ≤ 2 * Z F' p M V) (W : Finset ι) (hW : W ⊆ U) :
    Z F' p M (U \ W) ≤ 2 ^ #W * Z F' p M U := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert i W hi ih =>
    have h1 := ih ((subset_insert _ _).trans hW)
    have h2 := h (U \ W) sdiff_subset i (mem_sdiff.mpr ⟨hW (mem_insert_self _ _), hi⟩)
    rw [sdiff_insert, card_insert_of_notMem hi, pow_succ]
    linarith

/-- Lemma 1(1): each free part changes the partition function by a factor of at most two. -/
theorem erase_step (hp : 0 ≤ p) (hpn : p * Fintype.card α ≤ 1 / 4) {U : Finset ι} {i : ι}
    (hi : i ∈ U) (hG : KeyBounds F p ε (U.erase i)) {F' : Finset (Finset (ι × α))} (hF : F' ⊆ F)
    {M : Finset (ι × α)} (hM : IsPT M) (hd : Disjoint (supp M) U) :
    0 ≤ Z F' p M (U.erase i) ∧ Z F' p M (U.erase i) ≤ 2 * Z F' p M U := by
  have hd' : Disjoint (supp M) (U.erase i) := disjoint_of_subset_right (erase_subset _ _) hd
  have h0 := hG.nonneg F' hF M hM hd'
  refine ⟨h0, ?_⟩
  have h1 := Z_insert_part F' p (M := M) (notMem_erase i U)
  rw [insert_erase hi] at h1
  have h2 : ∑ y : α, Z F' p (insert (i, y) M) (U.erase i)
      ≤ Fintype.card α * (2 * Z F' p M (U.erase i)) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun y _ => hG.add F' hF M hM hd' (i, y) (notMem_erase i U)
      (disjoint_right.mp hd hi)
  have h3 := mul_le_mul_of_nonneg_left h2 hp
  have h4 := mul_le_mul_of_nonneg_right hpn h0
  nlinarith

/-- One term of the telescoping sum in Lemma 1(3). -/
theorem telescope_step (hp : 0 ≤ p) (hpn : 4 * p ≤ (Fintype.card α : ℝ)⁻¹) {U : Finset ι}
    (IH : ∀ V ⊂ U, KeyBounds F p ε V) (F' : Finset (Finset (ι × α))) (hF : F' ⊆ F)
    {M : Finset (ι × α)} (hM : IsPT M) (hd : Disjoint (supp M) U)
    (hE : ∀ V ⊆ U, ∀ i ∈ V, Z F' p M (V.erase i) ≤ 2 * Z F' p M V) (h0 : 0 ≤ Z F' p M U)
    {v : ι × α} (hvU : v.1 ∉ U) (hvM : v.1 ∉ supp M) (hc : Clean F' (insert v M))
    {A : Finset (Finset (ι × α))} (hA : A ⊆ F') (hA0 : {e ∈ F' | v ∉ e} ⊆ A)
    {e : Finset (ι × α)} (he : e ∈ F') :
    |Z A p (insert v M) U - Z (insert e A) p (insert v M) U| ≤
      if IsPT (M ∪ e) then
        2 * ((Fintype.card α : ℝ)⁻¹) ^ #(e \ insert v M) * Z F' p M U else 0 := by
  have hR : (0 : ℝ) ≤ if IsPT (M ∪ e) then
      2 * ((Fintype.card α : ℝ)⁻¹) ^ #(e \ insert v M) * Z F' p M U else 0 := by
    split_ifs
    · positivity
    · exact le_rfl
  rw [Z_insert_forbidden]
  split_ifs with hf hPT hPT
  · obtain ⟨hfU, hfP⟩ := mem_pts.mp hf
    set N := insert v M with hN
    set f := e \ N with hfdef
    have hNP : IsPT N := hM.insert hvM
    have hNU : Disjoint (supp N) U := by
      rw [hN, supp_insert, disjoint_insert_left]; exact ⟨hvU, hd⟩
    have hne : f.Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty_iff_subset]
      exact hc e he
    have hss : U \ supp f ⊂ U := by
      obtain ⟨x, hx⟩ := hne
      exact sdiff_ssubset hfU ⟨x.1, fst_mem_supp hx⟩
    have hG := IH _ hss
    have hAF := hA.trans hF
    have hNU' : Disjoint (supp N) (U \ supp f) := disjoint_of_subset_right sdiff_subset hNU
    have hMU' : Disjoint (supp M) (U \ supp f) := disjoint_of_subset_right sdiff_subset hd
    have hvU' : v.1 ∉ U \ supp f := fun h => hvU (sdiff_subset h)
    have hfN : Disjoint (supp f) (supp N) := disjoint_of_subset_left hfU hNU.symm
    -- add the vertices of `f`, then `v`, then restore the parts of `f`
    have s1 := hG.add_many hAF hNP hNU' f hfP disjoint_sdiff hfN
    have s2 := hG.add A hAF M hM hMU' v hvU' hvM
    have s3 : Z A p M (U \ supp f) = Z F' p M (U \ supp f) := by
      have t : {e ∈ A | v ∉ e} = {e ∈ F' | v ∉ e} := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => ⟨hA h.1, h.2⟩, fun h => ⟨hA0 (mem_filter.mpr h), h.2⟩⟩
      rw [← Z_filter_left hvU' hvM, t, Z_filter_left hvU' hvM]
    have s4 := erase_many hE (supp f) hfU
    rw [hfP.card_supp] at s4
    have s5 : 0 ≤ Z A p (N ∪ f) (U \ supp f) := by
      refine hG.nonneg A hAF _ (hNP.union hfP hfN.symm) ?_
      rw [supp_union, disjoint_union_left]
      exact ⟨hNU', disjoint_sdiff⟩
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hp, abs_of_nonneg s5]
    have c2 : (0 : ℝ) ≤ 2 ^ #f := by positivity
    have s6 : Z A p (N ∪ f) (U \ supp f) ≤ 2 ^ #f * (2 * (2 ^ #f * Z F' p M U)) := by
      refine s1.trans (mul_le_mul_of_nonneg_left ?_ c2)
      rw [s3] at s2
      linarith
    calc p ^ #f * Z A p (N ∪ f) (U \ supp f)
        ≤ p ^ #f * (2 ^ #f * (2 * (2 ^ #f * Z F' p M U))) :=
          mul_le_mul_of_nonneg_left s6 (by positivity)
      _ = 2 * (4 * p) ^ #f * Z F' p M U := by
          rw [show (4 * p) = 2 * 2 * p by ring, mul_pow, mul_pow]; ring
      _ ≤ 2 * ((Fintype.card α : ℝ)⁻¹) ^ #f * Z F' p M U := by gcongr
  · refine absurd ?_ hPT
    obtain ⟨hfU, hfP⟩ := mem_pts.mp hf
    have hNP : IsPT (insert v M) := hM.insert hvM
    refine (hNP.union hfP ?_).mono ?_
    · refine disjoint_of_subset_right hfU ?_
      rw [supp_insert, disjoint_insert_left]; exact ⟨hvU, hd⟩
    · intro x hx
      rw [union_sdiff_self_eq_union]
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ (mem_insert_of_mem h)
      · exact mem_union_right _ h
  · rw [ite_eq_left hPT] at hR; rwa [abs_zero]
  · simp

/-- **Lemma 1.** All four conclusions hold for every set of free parts. -/
theorem key_lemma (hp : 0 ≤ p) (hpn : 4 * p ≤ (Fintype.card α : ℝ)⁻¹) (hH : Hyp F ε)
    (hε : ε ≤ 1 / 2) (U : Finset ι) : KeyBounds F p ε U := by
  have hpn' : p * Fintype.card α ≤ 1 / 4 := by
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
    · simp [h]
    · have h' : (0 : ℝ) < Fintype.card α := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right hpn h'.le
      rw [inv_mul_cancel₀ h'.ne'] at this
      linarith
  induction U using Finset.strongInduction with
  | H U IH =>
  have hE : ∀ F' ⊆ F, ∀ M, IsPT M → Disjoint (supp M) U → ∀ i ∈ U,
      0 ≤ Z F' p M (U.erase i) ∧ Z F' p M (U.erase i) ≤ 2 * Z F' p M U :=
    fun F' hF M hM hd i hi => erase_step hp hpn' hi (IH _ (erase_ssubset hi)) hF hM hd
  have h0 : ∀ F' ⊆ F, ∀ M, IsPT M → Disjoint (supp M) U → 0 ≤ Z F' p M U := by
    intro F' hF M hM hd
    rcases U.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [Z_empty]; split_ifs <;> norm_num
    · have := hE F' hF M hM hd i hi; linarith
  have hC : ∀ F' ⊆ F, ∀ M, IsPT M → Disjoint (supp M) U → ∀ v : ι × α, v.1 ∉ U →
      v.1 ∉ supp M → Clean F' (insert v M) →
      |Z F' p (insert v M) U - Z F' p M U| ≤ 2 * ε * Z F' p M U := by
    intro F' hF M hM hd v hvU hvM hc
    set w : Finset (ι × α) → ℝ := fun e => if IsPT (M ∪ e) then
        2 * ((Fintype.card α : ℝ)⁻¹) ^ #(e \ insert v M) * Z F' p M U else 0 with hw
    set F₀ := {e ∈ F' | v ∉ e} with hF₀
    have hE' : ∀ V ⊆ U, ∀ i ∈ V, Z F' p M (V.erase i) ≤ 2 * Z F' p M V := by
      intro V hV i hi
      rcases eq_or_ssubset_of_subset hV with rfl | hV'
      · exact (hE F' hF M hM hd i hi).2
      · exact (IH V hV').erase F' hF M hM (disjoint_of_subset_right hV hd) i hi
    have tel : ∀ B ⊆ {e ∈ F' | v ∈ e},
        |Z (F₀ ∪ B) p (insert v M) U - Z F₀ p (insert v M) U| ≤ ∑ e ∈ B, w e := by
      intro B
      induction B using Finset.induction_on with
      | empty => simp
      | insert e B he ih =>
        intro hB
        have hB' := (subset_insert e B).trans hB
        have heF := (mem_filter.mp (hB (mem_insert_self _ _))).1
        have t1 := ih hB'
        have t2 := telescope_step hp hpn IH F' hF hM hd hE' (h0 F' hF M hM hd) hvU hvM hc
          (A := F₀ ∪ B) (union_subset (filter_subset _ _) (hB'.trans (filter_subset _ _)))
          subset_union_left heF
        rw [sum_insert he, union_insert]
        rw [abs_sub_comm] at t2
        calc |Z (insert e (F₀ ∪ B)) p (insert v M) U - Z F₀ p (insert v M) U|
            ≤ |Z (insert e (F₀ ∪ B)) p (insert v M) U - Z (F₀ ∪ B) p (insert v M) U|
              + |Z (F₀ ∪ B) p (insert v M) U - Z F₀ p (insert v M) U| := abs_sub_le _ _ _
          _ ≤ w e + ∑ e ∈ B, w e := add_le_add t2 t1
    have t := tel _ (Subset.refl _)
    rw [hF₀, union_comm, filter_union_filter_not_eq] at t
    rw [Z_insert_free (F' := {e ∈ F' | v ∉ e}) (fun e he => (mem_filter.mp he).2),
      Z_filter_left hvU hvM] at t
    refine t.trans ?_
    have hsum : ∑ e ∈ F' with v ∈ e, w e
        = 2 * (∑ e ∈ F' with v ∈ e ∧ IsPT (M ∪ e) ∧ ¬ e ⊆ insert v M,
            ((Fintype.card α : ℝ)⁻¹) ^ #(e \ insert v M)) * Z F' p M U := by
      rw [mul_sum, sum_mul, hw, ← sum_filter, filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2, hc e h.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
    rw [hsum]
    have hle : ∑ e ∈ F' with v ∈ e ∧ IsPT (M ∪ e) ∧ ¬ e ⊆ insert v M,
        ((Fintype.card α : ℝ)⁻¹) ^ #(e \ insert v M) ≤ ε :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hF)
        fun _ _ _ => by positivity).trans (hH M hM v hvM)
    have := h0 F' hF M hM hd
    gcongr
  refine ⟨h0, fun F' hF M hM hd i hi => (hE F' hF M hM hd i hi).2, ?_, hC⟩
  intro F' hF M hM hd v hvU hvM
  have h1 := h0 F' hF M hM hd
  by_cases hc : Clean F' (insert v M)
  · have h2 := (abs_le.mp (hC F' hF M hM hd v hvU hvM hc)).2
    nlinarith
  · rw [Z_of_not_clean hc]; linarith

/-- Strict positivity in Lemma 1(1). -/
theorem Z_pos (hp : 0 ≤ p) (hpn : 4 * p ≤ (Fintype.card α : ℝ)⁻¹) (hH : Hyp F ε)
    (hε : ε ≤ 1 / 2) {F' : Finset (Finset (ι × α))} (hF : F' ⊆ F) {M : Finset (ι × α)}
    (hM : IsPT M) (hc : Clean F' M) (U : Finset ι) (hd : Disjoint (supp M) U) :
    0 < Z F' p M U := by
  have h := erase_many (F' := F') (p := p) (M := M) (U := U)
    (fun V hV i hi => (key_lemma hp hpn hH hε V).erase F' hF M hM
      (disjoint_of_subset_right hV hd) i hi) U (Subset.refl _)
  rw [sdiff_self, bot_eq_empty, Z_empty, ite_eq_left hc] at h
  exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos h) (by positivity)

end OptimalExponent
