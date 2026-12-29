module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.Host
public import OptimalExponent.Numerics

/-!
# Theorem A: fractional clique decompositions at the optimal exponent
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- The lift of the vertex set `x` along an injective choice of parts. -/
def lift (x : Finset V) (φ : x ↪ ι) : Finset (ι × V) := univ.image fun y : x => (φ y, y.1)

theorem mem_lift {x : Finset V} {φ : x ↪ ι} {a : ι × V} :
    a ∈ lift x φ ↔ ∃ h : a.2 ∈ x, φ ⟨a.2, h⟩ = a.1 := by
  obtain ⟨i, y⟩ := a
  simp only [lift, mem_image, mem_univ, true_and, Prod.mk.injEq, Subtype.exists]
  constructor
  · rintro ⟨z, hz, h1, rfl⟩; exact ⟨hz, h1⟩
  · rintro ⟨h, h1⟩; exact ⟨y, h, h1, rfl⟩

theorem lift_inj {x : Finset V} (φ : x ↪ ι) :
    ∀ a ∈ lift x φ, ∀ b ∈ lift x φ, a.2 = b.2 → a = b := by
  rintro ⟨i, y⟩ ha ⟨j, z⟩ hb (rfl : y = z)
  obtain ⟨h, h1⟩ := mem_lift.mp ha
  obtain ⟨h', h2⟩ := mem_lift.mp hb
  simp only at h1 h2
  rw [← h1, ← h2]

theorem isPT_lift {x : Finset V} (φ : x ↪ ι) : IsPT (lift x φ) := by
  rintro ⟨i, y⟩ ha ⟨j, z⟩ hb (rfl : i = j)
  obtain ⟨h, h1⟩ := mem_lift.mp ha
  obtain ⟨h', h2⟩ := mem_lift.mp hb
  have := φ.injective (h1.trans h2.symm)
  simp only [Subtype.mk.injEq] at this
  rw [this]

theorem proj_lift {x : Finset V} (φ : x ↪ ι) : proj (lift x φ) = x := by
  ext y
  simp only [proj, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact (mem_lift.mp ha).1
  · intro hy; exact ⟨(φ ⟨y, hy⟩, y), mem_lift.mpr ⟨hy, rfl⟩, rfl⟩

theorem card_lift {x : Finset V} (φ : x ↪ ι) : #(lift x φ) = #x := by
  conv_rhs => rw [← proj_lift φ]
  exact (card_image_of_injOn fun a ha b hb e => lift_inj φ a ha b hb e).symm

variable [Fintype ι]

/-- A transversal with injective projection contains exactly one lift of each vertex set that it
covers, and none of the others. -/
theorem sum_lift_subset {S : Finset (ι × V)} (hS : IsPT S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a = b) (x : Finset V) (c : ℝ) :
    ∑ φ : x ↪ ι, (if lift x φ ⊆ S then c else 0) = if x ⊆ proj S then c else 0 := by
  split_ifs with hx
  · have h1 : ∀ y : x, ∃ i, (i, y.1) ∈ S := by
      rintro ⟨y, hy⟩
      obtain ⟨⟨i, z⟩, ha, rfl⟩ := mem_image.mp (hx hy)
      exact ⟨i, ha⟩
    choose f hf using h1
    let φ : x ↪ ι := ⟨f, fun y z h => by
      have := hS _ (hf y) _ (hf z) h
      exact Subtype.ext (congrArg Prod.snd this)⟩
    have hφ : lift x φ ⊆ S := by
      rintro ⟨i, y⟩ ha
      obtain ⟨h, h2⟩ := mem_lift.mp ha
      have := hf ⟨y, h⟩
      change f ⟨y, h⟩ = i at h2
      rwa [h2] at this
    rw [sum_eq_single φ, ite_eq_left hφ]
    · intro ψ _ hne
      refine ite_eq_right fun hψ => hne ?_
      ext y
      have h3 : (ψ y, y.1) ∈ S := hψ (mem_lift.mpr ⟨y.2, rfl⟩)
      exact congrArg Prod.fst (hinj _ h3 _ (hf y) rfl)
    · exact fun h => absurd (mem_univ _) h
  · refine sum_eq_zero fun φ _ => ite_eq_right fun h => hx ?_
    rw [← proj_lift φ]; exact proj_mono h

variable [Fintype V] {r : ℕ} {G : Finset (Finset V)}

/-- Clique weights read off the random clean transversal. -/
def cliqueWeight (ι : Type*) [DecidableEq ι] [Fintype ι] (r h : ℕ) (G : Finset (Finset V))
    (p : ℝ) (Q : Finset V) : ℝ :=
  if #Q = h then ((Fintype.card ι).descFactorial r * p ^ r : ℝ)⁻¹ *
    ∑ S ∈ pts (univ : Finset ι) with h ≤ #S ∧ Q ⊆ proj S,
      law (host r G) p S / (#S - r).choose (h - r)
  else 0

/-- The edge loads of `cliqueWeight`, in terms of the random transversal. -/
theorem load_cliqueWeight {h : ℕ} (hrh : r ≤ h) (p : ℝ) {x : Finset V} (hx : #x = r) :
    ∑ Q with x ⊆ Q, cliqueWeight ι r h G p Q
      = ((Fintype.card ι).descFactorial r * p ^ r : ℝ)⁻¹ * ∑ φ : x ↪ ι,
        ∑ S ∈ pts univ with lift x φ ⊆ S ∧ h ≤ #S, law (host r G) p S := by
  set c := ((Fintype.card ι).descFactorial r * p ^ r : ℝ)⁻¹ with hc
  have key : ∀ S ∈ pts (α := V) (univ : Finset ι),
      ∑ Q with x ⊆ Q, (if #Q = h then
        (if h ≤ #S ∧ Q ⊆ proj S then law (host r G) p S / (#S - r).choose (h - r) else 0) else 0)
      = ∑ φ : x ↪ ι, if lift x φ ⊆ S then
          (if h ≤ #S then law (host r G) p S else 0) else 0 := by
    intro S hS
    by_cases hcl : Clean (host r G) S
    swap
    · simp [law_of_not_clean hcl]
    rw [sum_lift_subset (mem_pts.mp hS).2 hcl.inj]
    by_cases hhS : h ≤ #S
    swap
    · simp [hhS]
    simp only [hhS, true_and, ite_true]
    rw [← sum_filter, ← sum_filter, filter_filter, filter_filter, sum_const, nsmul_eq_mul]
    have e1 : ({Q | x ⊆ Q ∧ #Q = h ∧ Q ⊆ proj S} : Finset (Finset V))
        = {Q ∈ (proj S).powersetCard h | x ⊆ Q} := by
      ext Q; simp only [mem_filter, mem_univ, true_and, mem_powersetCard]; tauto
    rw [e1]
    split_ifs with hxS
    · rw [card_between hxS (by omega), hcl.card_proj, hx]
      have : ((#S - r).choose (h - r) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      field_simp
    · rw [card_eq_zero.mpr, Nat.cast_zero, zero_mul]
      rw [filter_eq_empty_iff]
      exact fun Q hQ hxQ => hxS (hxQ.trans (mem_powersetCard.mp hQ).1)
  have e2 : ∀ Q, cliqueWeight ι r h G p Q = c * ∑ S ∈ pts (univ : Finset ι),
      if #Q = h then (if h ≤ #S ∧ Q ⊆ proj S then
        law (host r G) p S / (#S - r).choose (h - r) else 0) else 0 := by
    intro Q
    unfold cliqueWeight
    split_ifs with h1
    · rw [sum_filter]
    · simp
  simp only [e2]
  rw [← mul_sum, sum_comm, sum_congr rfl key, sum_comm]
  congr 1
  refine sum_congr rfl fun φ _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> tauto

/-- **Theorem 1.1 (fractional theorem), general form.** Let `q > r ≥ 2` and
`γ ≤ 1 / (16 C(12rq-1, r-1))`. Every `r`-graph with minimum codegree at least `(1-γ)n` has a
fractional `K_q^(r)`-decomposition. No lower bound on `n` is needed. -/
theorem fractional {q : ℕ} (hr : 2 ≤ r) (hqr : r < q) {γ : ℝ}
    (hγ : γ ≤ 1 / (16 * ((12 * r * q - 1).choose (r - 1) : ℝ)))
    (hG : IsUniform r G) (hd : MinCodegree r G ((1 - γ) * Fintype.card V)) :
    FracDecomposable r q G := by
  classical
  -- with fewer than `r - 1` vertices there are no edges
  rcases Nat.lt_or_ge (Fintype.card V) (r - 1) with hsmall | hbig
  · refine ⟨0, by simp, by simp, fun e he => ?_⟩
    have := (card_le_univ e).trans_lt hsmall
    rw [hG e he] at this; omega
  have hV : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  obtain ⟨A, hA⟩ : ∃ A : Finset V, #A = r - 1 := by
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := r - 1)
      (by rwa [card_univ])
    exact ⟨A, hA⟩
  have hγn : (r : ℝ) - 1 ≤ γ * Fintype.card V := by
    have := (Nat.cast_nonneg (α := ℝ) _).trans (card_nonNbr (by omega) hG hd hA)
    linarith
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hV
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hγ0 : 0 < γ := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) hγn) hn0.le
  set N := 12 * r * q with hN
  have hrN : r < N := by rw [hN]; nlinarith
  set C : ℝ := ((N - 1).choose (r - 1) : ℝ) with hC
  have hrC : (r : ℝ) ≤ C := by
    rw [hC]
    have h1 : r ≤ (N - 1).choose (r - 1) := by
      have h2 := Nat.choose_le_choose (r - 1) (show r ≤ N - 1 by omega)
      have h3 : r.choose (r - 1) = r := by
        rw [Nat.choose_symm_of_eq_add (show r = (r - 1) + 1 by omega), Nat.choose_one_right]
      omega
    exact_mod_cast h1
  have hC0 : 0 < C := by linarith
  have hγC : γ * C ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_right hγ hC0.le
    refine this.trans_eq ?_
    field_simp
  have hrγ : (r : ℝ) * γ ≤ 1 / 16 := by nlinarith
  -- hypothesis H(1/16)
  let F := host (ι := Fin N) r G
  have hH : Hyp F (1 / 16) := fun M hM v hv => by
    have := host_hyp (ι := Fin N) hr (by simpa using hrN) hG hd hγn M hM v hv
    rw [Fintype.card_fin] at this
    exact this.trans hγC
  set p : ℝ := 1 / 4 / n with hp
  have hp0 : 0 < p := by positivity
  have hpn : 4 * p ≤ n⁻¹ := by rw [hp]; exact le_of_eq (by field_simp)
  have hlaw : ∀ S ∈ pts (α := V) (univ : Finset (Fin N)), 0 ≤ law F p S := fun S hS =>
    law_nonneg hp0.le hpn hH (by norm_num) (mem_pts.mp hS).2
  set D : ℝ := (N.descFactorial r : ℝ) with hD
  have hD0 : 0 < D := by
    rw [hD]; exact_mod_cast Nat.descFactorial_pos.mpr hrN.le
  set η : ℝ := ((r * q).choose r : ℝ)⁻¹ with hη
  -- the mass above a lift of an edge
  have hmass : ∀ x ∈ G, ∀ φ : x ↪ Fin N,
      p ^ r * (1 - η) ≤ ∑ S ∈ pts univ with lift x φ ⊆ S ∧ r * q ≤ #S, law F p S ∧
      ∑ S ∈ pts univ with lift x φ ⊆ S ∧ r * q ≤ #S, law F p S ≤ p ^ r := by
    intro x hx φ
    have hcard : #(lift x φ) = r := (card_lift φ).trans (hG x hx)
    have hclean : Clean F (lift x φ) :=
      clean_lift hcard (lift_inj φ) ((proj_lift φ).symm ▸ hx)
    have h1 := law_superset F p (isPT_lift φ)
    rw [ite_eq_left hclean, hcard] at h1
    have h2 := law_tail (F := F) (ε := 1 / 16) (ρ := 1 / 16) (θ := 1 / 4)
      (z := Real.exp (-1)) (by norm_num) (by norm_num) hH (by norm_num) (isPT_lift φ) hcard
      (fun i _ => (host_rho hr hG hd hcard (lift_inj φ) ((proj_lift φ).symm ▸ hx) i).trans
        (mul_le_mul_of_nonneg_right hrγ hn0.le))
      (Real.exp_pos _) (by rw [Real.exp_lt_one_iff]; norm_num) (r * q)
    rw [Fintype.card_fin] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (size_estimate hr hqr) (by positivity))
    have h4 : ∑ S ∈ pts univ with lift x φ ⊆ S, law F p S
        = ∑ S ∈ pts univ with lift x φ ⊆ S ∧ r * q ≤ #S, law F p S
          + ∑ S ∈ pts univ with lift x φ ⊆ S ∧ #S < r * q, law F p S := by
      rw [← sum_filter_add_sum_filter_not _ (fun S => r * q ≤ #S), filter_filter, filter_filter]
      simp only [not_le]
    have h5 : 0 ≤ ∑ S ∈ pts univ with lift x φ ⊆ S ∧ #S < r * q, law F p S :=
      sum_nonneg fun S hS => hlaw S (mem_filter.mp hS).1
    constructor <;> linarith
  have hrq : r ≤ r * q := Nat.le_mul_of_pos_right r (by omega)
  have hload : ∀ x ∈ G, ∑ Q with x ⊆ Q, cliqueWeight (Fin N) r (r * q) G p Q
      = (D * p ^ r)⁻¹ * ∑ φ : x ↪ Fin N,
        ∑ S ∈ pts univ with lift x φ ⊆ S ∧ r * q ≤ #S, law F p S := fun x hx => by
    rw [load_cliqueWeight hrq p (hG x hx), Fintype.card_fin]
  have hcount : ∀ x ∈ G, (Fintype.card (x ↪ Fin N) : ℝ) = D := fun x hx => by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hG x hx]
  have hDp : 0 < D * p ^ r := by positivity
  refine fixing hr hqr hG (cliqueWeight (Fin N) r (r * q) G p) (fun Q => ?_) (fun Q hQ => ?_)
    (fun x hx => ?_) (fun x hx => ?_)
  · unfold cliqueWeight
    split_ifs
    · rw [Fintype.card_fin]
      exact mul_nonneg (inv_pos.mpr hDp).le (sum_nonneg fun S hS =>
        div_nonneg (hlaw S (mem_filter.mp hS).1) (Nat.cast_nonneg _))
    · exact le_rfl
  · unfold cliqueWeight
    split_ifs with hQc
    · refine mul_eq_zero_of_right _ (sum_eq_zero fun S hS => ?_)
      obtain ⟨h1, -, h3⟩ := mem_filter.mp hS
      have : ¬ Clean (host r G) S := fun hcl =>
        hQ ⟨hQc, fun e he her => hcl.edges (mem_pts.mp h1).2 (he.trans h3) her⟩
      rw [law_of_not_clean this, zero_div]
    · rfl
  · rw [hload x hx]
    have := sum_le_sum fun φ (_ : φ ∈ (univ : Finset (x ↪ Fin N))) => (hmass x hx φ).1
    rw [sum_const, card_univ, nsmul_eq_mul, hcount x hx] at this
    rw [le_inv_mul_iff₀ hDp]
    linarith
  · rw [hload x hx]
    have := sum_le_sum fun φ (_ : φ ∈ (univ : Finset (x ↪ Fin N))) => (hmass x hx φ).2
    rw [sum_const, card_univ, nsmul_eq_mul, hcount x hx] at this
    rw [inv_mul_le_iff₀ hDp]
    linarith

end OptimalExponent
