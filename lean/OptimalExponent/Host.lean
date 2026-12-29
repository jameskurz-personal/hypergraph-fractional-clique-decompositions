module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.Law
public import OptimalExponent.Hypergraph

/-!
# The forbidden family of a dense hypergraph

Each part is a copy of the vertex set `V`. Two copies of one vertex are forbidden, and so is every
transversal `r`-set that projects to a non-edge of `G`. We verify hypothesis `H(ε)`.
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- The projection to `V`. -/
def proj (S : Finset (ι × V)) : Finset V := S.image Prod.snd

/-- `T` is an `r`-set projecting to `r` distinct vertices that do not form an edge. -/
def Bad (r : ℕ) (G : Finset (Finset V)) (e : Finset (ι × V)) : Prop :=
  #e = r ∧ #(proj e) = r ∧ proj e ∉ G

/-- `e` consists of two copies of one vertex in different parts. -/
def Twin (e : Finset (ι × V)) : Prop := ∃ i j x, i ≠ j ∧ e = {(i, x), (j, x)}

open Classical in
/-- The forbidden family of `G`. -/
def host [Fintype ι] [Fintype V] (r : ℕ) (G : Finset (Finset V)) : Finset (Finset (ι × V)) :=
  {e | Twin e ∨ IsPT e ∧ Bad r G e}

omit [DecidableEq ι] in
theorem proj_mono {S T : Finset (ι × V)} (h : S ⊆ T) : proj S ⊆ proj T := image_subset_image h

@[simp] theorem proj_insert (v : ι × V) (S : Finset (ι × V)) :
    proj (insert v S) = insert v.2 (proj S) := image_insert ..

section Clean
variable [Fintype ι] [Fintype V] {r : ℕ} {G : Finset (Finset V)}

theorem mem_host {e : Finset (ι × V)} : e ∈ host r G ↔ Twin e ∨ IsPT e ∧ Bad r G e := by
  simp [host]

theorem empty_notMem_host (hr : r ≠ 0) : ∅ ∉ host (ι := ι) r G := by
  rw [mem_host]
  rintro (⟨i, j, x, -, h⟩ | ⟨-, h, -⟩)
  · exact absurd h.symm (ne_empty_iff_nonempty.mpr (insert_nonempty _ _))
  · exact hr (by simpa using h.symm)

/-- Clean transversals project injectively. -/
theorem Clean.inj {S : Finset (ι × V)} (h : Clean (host r G) S) :
    ∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a = b := by
  rintro ⟨i, x⟩ ha ⟨j, y⟩ hb (rfl : x = y)
  by_contra hne
  have hij : i ≠ j := fun e => hne (by rw [e])
  refine h {(i, x), (j, x)} (mem_host.mpr (Or.inl ⟨i, j, x, hij, rfl⟩)) ?_
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact ha
  · rw [mem_singleton.mp hv]; exact hb

theorem Clean.card_proj {S : Finset (ι × V)} (h : Clean (host r G) S) : #(proj S) = #S :=
  card_image_of_injOn fun a ha b hb e => h.inj a ha b hb e

/-- Clean transversals project to cliques. -/
theorem Clean.edges {S : Finset (ι × V)} (h : Clean (host r G) S) (hS : IsPT S)
    {e : Finset V} (he : e ⊆ proj S) (her : #e = r) : e ∈ G := by
  by_contra hG
  set S' := {a ∈ S | a.2 ∈ e} with hS'
  have hp : proj S' = e := by
    ext x
    simp only [proj, mem_image, hS', mem_filter]
    constructor
    · rintro ⟨a, ⟨-, h1⟩, rfl⟩; exact h1
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (he hx)
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
  have hc : #S' = r := by
    rw [← her, ← hp]
    exact (card_image_of_injOn fun a ha b hb e =>
      h.inj a (filter_subset _ _ ha) b (filter_subset _ _ hb) e).symm
  exact h S' (mem_host.mpr (Or.inr ⟨hS.mono (filter_subset _ _), hc, hp ▸ her, hp ▸ hG⟩))
    (filter_subset _ _)

/-- A lift of an edge is clean. -/
theorem clean_lift {g : Finset (ι × V)} (hgr : #g = r)
    (hinj : ∀ a ∈ g, ∀ b ∈ g, a.2 = b.2 → a = b) (hgG : proj g ∈ G) : Clean (host r G) g := by
  intro e he hs
  rcases mem_host.mp he with ⟨i, j, x, hij, rfl⟩ | ⟨-, h1, -, h3⟩
  · have := hinj (i, x) (hs (by simp)) (j, x) (hs (by simp)) rfl
    exact hij (congrArg Prod.fst this)
  · rw [eq_of_subset_of_card_le hs (by omega)] at h3
    exact h3 hgG

end Clean

section Count
variable [Fintype V] {r : ℕ} {G : Finset (Finset V)} {γ : ℝ}

/-- The vertices that do not extend `A` to an edge. -/
def nonNbr (G : Finset (Finset V)) (A : Finset V) : Finset V := {y | y ∉ A ∧ insert y A ∉ G}

/-- At most `γn - (r-1)` further vertices fail to extend an `(r-1)`-set. -/
theorem card_nonNbr (hr : 1 ≤ r) (hG : IsUniform r G)
    (hd : MinCodegree r G ((1 - γ) * Fintype.card V)) {A : Finset V} (hA : #A = r - 1) :
    (#(nonNbr G A) : ℝ) ≤ γ * Fintype.card V - (r - 1) := by
  have h1 : degree G A ≤ #{y | y ∉ A ∧ insert y A ∈ G} := by
    refine le_trans (card_le_card ?_) (card_image_le (f := fun y => insert y A))
    intro e he
    obtain ⟨heG, hAe⟩ := mem_filter.mp he
    have hc : #(e \ A) = 1 := by rw [card_sdiff_of_subset hAe, hG e heG, hA]; omega
    obtain ⟨y, hy⟩ := card_eq_one.mp hc
    have hyA : y ∉ A := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).2
    have hins : insert y A = e := by
      rw [insert_eq, ← hy, sdiff_union_of_subset hAe]
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hyA, hins ▸ heG⟩, hins⟩
  have h2 : #A + #{y | y ∉ A ∧ insert y A ∈ G} + #(nonNbr G A) = Fintype.card V := by
    rw [nonNbr, ← card_union_of_disjoint, ← card_union_of_disjoint, ← card_univ]
    · congr 1; ext y; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro y; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro y; simp only [mem_filter, mem_univ, true_and]; tauto
  have h3 := hd A hA
  have h1' : (degree G A : ℝ) ≤ #{y | y ∉ A ∧ insert y A ∈ G} := by exact_mod_cast h1
  have h2' : ((r : ℝ) - 1) + #{y | y ∉ A ∧ insert y A ∈ G} + #(nonNbr G A)
      = Fintype.card V := by
    rw [← h2, hA]; push_cast [Nat.cast_sub hr]; ring
  linarith

/-- Transversals whose support is exactly `J`. -/
def full (J : Finset ι) : Finset (Finset (ι × V)) := {T ∈ pts J | supp T = J}

theorem sum_full_insert {i : ι} {J : Finset ι} (hi : i ∉ J) (g : Finset (ι × V) → ℝ) :
    ∑ T ∈ full (insert i J), g T = ∑ y : V, ∑ T ∈ full J, g (insert (i, y) T) := by
  unfold full
  rw [sum_filter, sum_pts_insert hi, sum_eq_zero, zero_add]
  · refine sum_congr rfl fun y _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun T hT => ?_
    have h1 : i ∉ supp T := fun h => hi ((mem_pts.mp hT).1 h)
    have : supp (insert (i, y) T) = insert i J ↔ supp T = J := by
      rw [supp_insert]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg (fun s => s.erase i) h
      simpa only [erase_insert h1, erase_insert hi] using this
    simp only [this]
  · intro T hT
    refine ite_eq_right fun h : supp T = insert i J => hi ((mem_pts.mp hT).1 ?_)
    rw [h]; exact mem_insert_self _ _

/-- The weight of a vertex relative to `M`: one on `M`, zero elsewhere in the parts of `M`, and
`1/n` in the parts that `M` misses. -/
def wt (M : Finset (ι × V)) (x : ι × V) : ℝ :=
  if x ∈ M then 1 else if x.1 ∈ supp M then 0 else (Fintype.card V : ℝ)⁻¹

theorem wt_nonneg (M : Finset (ι × V)) (x : ι × V) : 0 ≤ wt M x := by
  unfold wt; split_ifs <;> positivity

theorem sum_wt_le {M : Finset (ι × V)} (hM : IsPT M) (i : ι) : ∑ y : V, wt M (i, y) ≤ 1 := by
  by_cases hi : i ∈ supp M
  · obtain ⟨x, hx⟩ := mem_supp.mp hi
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp [wt, hx]
    · intro y _ hy
      have : (i, y) ∉ M := fun h => hy (congrArg Prod.snd (hM _ h _ hx rfl))
      simp [wt, this, hi]
  · have : ∀ y : V, wt M (i, y) = (Fintype.card V : ℝ)⁻¹ := fun y => by
      have : (i, y) ∉ M := notMem_of_supp (v := (i, y)) hi
      simp [wt, this, hi]
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_le_one

/-- Completing `M` on a set `J` of parts has total weight at most one. -/
theorem sum_full_le {M : Finset (ι × V)} (hM : IsPT M) (J : Finset ι) :
    ∑ T ∈ full J, ∏ x ∈ T, wt M x ≤ 1 := by
  induction J using Finset.induction_on with
  | empty =>
    rw [full, pts_empty, filter_singleton, supp_empty, ite_eq_left rfl]; simp
  | insert i J hi ih =>
    rw [sum_full_insert hi]
    have : ∀ y : V, ∑ T ∈ full J, ∏ x ∈ insert (i, y) T, wt M x
        = wt M (i, y) * ∑ T ∈ full J, ∏ x ∈ T, wt M x := by
      intro y
      rw [mul_sum]
      refine sum_congr rfl fun T hT => prod_insert (notMem_of_supp fun h => hi ?_)
      exact (mem_filter.mp hT).2 ▸ h
    rw [sum_congr rfl fun y _ => this y, ← sum_mul]
    exact (mul_le_of_le_one_left (sum_nonneg fun T _ => prod_nonneg fun x _ => wt_nonneg M x)
      (sum_wt_le hM i)).trans ih

open Classical in
/-- For a set `J` of `r-1` parts, not all met by `M`, the forbidden completions have total weight
at most `γ - (r-1)/n`. -/
theorem bad_weight_le (hr : 1 ≤ r) (hG : IsUniform r G)
    (hd : MinCodegree r G ((1 - γ) * Fintype.card V)) (hγ : (r : ℝ) - 1 ≤ γ * Fintype.card V)
    {M : Finset (ι × V)} (hM : IsPT M) {v : ι × V} {J : Finset ι} (hJ : #J = r - 1)
    (hvJ : v.1 ∉ J) (hJM : ¬ J ⊆ supp M) :
    ∑ T ∈ full J, (if Bad r G (insert v T) then ∏ x ∈ T, wt M x else 0)
      ≤ (Fintype.card V : ℝ)⁻¹ * (γ * Fintype.card V - (r - 1)) := by
  obtain ⟨j, hj, hjM⟩ := not_subset.mp hJM
  obtain ⟨A, hjA, rfl⟩ : ∃ A, j ∉ A ∧ insert j A = J := ⟨J.erase j, notMem_erase _ _,
    insert_erase hj⟩
  rw [sum_full_insert hjA, sum_comm]
  set B := (Fintype.card V : ℝ)⁻¹ * (γ * Fintype.card V - (r - 1)) with hB
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (by linarith)
  have step : ∀ T ∈ full (V := V) A,
      ∑ y : V, (if Bad r G (insert v (insert (j, y) T)) then
        ∏ x ∈ insert (j, y) T, wt M x else 0) ≤ (∏ x ∈ T, wt M x) * B := by
    intro T hT
    have hTs := (mem_filter.mp hT).2
    have hTP := (mem_pts.mp (mem_filter.mp hT).1).2
    have hP : 0 ≤ ∏ x ∈ T, wt M x := prod_nonneg fun x _ => wt_nonneg M x
    have e1 : ∀ y : V, ∏ x ∈ insert (j, y) T, wt M x
        = (Fintype.card V : ℝ)⁻¹ * ∏ x ∈ T, wt M x := by
      intro y
      rw [prod_insert (notMem_of_supp (v := (j, y)) (hTs ▸ hjA))]
      congr 1
      have : (j, y) ∉ M := notMem_of_supp (v := (j, y)) hjM
      simp [wt, this, hjM]
    simp only [e1]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    -- the last vertex is a non-neighbour of the other `r-1` projections
    have e2 : (#{y : V | Bad r G (insert v (insert (j, y) T))} : ℝ)
        ≤ γ * Fintype.card V - (r - 1) := by
      by_cases hc : #(proj (insert v T)) = r - 1
      · refine le_trans ?_ (card_nonNbr hr hG hd hc)
        refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
        obtain ⟨-, h2, h3⟩ := (mem_filter.mp hy).2
        rw [insert_comm, proj_insert] at h2 h3
        refine mem_filter.mpr ⟨mem_univ _, fun h => ?_, h3⟩
        rw [insert_eq_of_mem h] at h2; omega
      · rw [card_eq_zero.mpr, Nat.cast_zero]
        · linarith
        · rw [filter_eq_empty_iff]
          rintro y - ⟨-, h2, -⟩
          rw [insert_comm, proj_insert] at h2
          have a1 := card_insert_le y (proj (insert v T))
          have a2 : #(proj (insert v T)) ≤ #(insert v T) := card_image_le
          have a3 := card_insert_le v T
          have a4 : #T = #A := by rw [← hTs, hTP.card_supp]
          rw [card_insert_of_notMem hjA] at hJ
          simp only at h2
          omega
    calc _ ≤ (γ * Fintype.card V - (r - 1)) * ((Fintype.card V : ℝ)⁻¹ * ∏ x ∈ T, wt M x) :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = _ := by rw [hB]; ring
  refine (sum_le_sum step).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left hB0 (sum_full_le hM A)

variable [Fintype ι]

omit [Fintype ι] in
/-- The weight in `H(ε)` as a product of vertex weights. -/
theorem weight_eq {M e : Finset (ι × V)} {v : ι × V} (hP : IsPT (M ∪ e)) :
    ((Fintype.card V : ℝ)⁻¹) ^ #(e \ insert v M) = ∏ x ∈ e.erase v, wt M x := by
  have : ∀ x ∈ e.erase v, wt M x = if x ∈ M then 1 else (Fintype.card V : ℝ)⁻¹ := by
    intro x hx
    unfold wt
    split_ifs with h1 h2
    · rfl
    · obtain ⟨y, hy⟩ := mem_supp.mp h2
      have := hP x (mem_union_right _ (mem_of_mem_erase hx)) _ (mem_union_left _ hy) rfl
      exact absurd (this ▸ hy) h1
    · rfl
  rw [prod_congr rfl this, prod_ite, prod_const_one, one_mul, prod_const]
  congr 2
  ext x; simp only [mem_sdiff, mem_insert, mem_filter, mem_erase]; tauto

/-- **Hypothesis H(ε) for the host family**, with `ε = γ C(N-1, r-1)`. -/
theorem host_hyp (hr : 2 ≤ r) (hrN : r < Fintype.card ι) (hG : IsUniform r G)
    (hd : MinCodegree r G ((1 - γ) * Fintype.card V)) (hγ : (r : ℝ) - 1 ≤ γ * Fintype.card V) :
    Hyp (host (ι := ι) r G) (γ * (Fintype.card ι - 1).choose (r - 1)) := by
  classical
  intro M hM v hv
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast (Fintype.card_pos_iff (α := V)).mpr ⟨v.2⟩
  set N := Fintype.card ι with hN
  set s := {e ∈ host (ι := ι) r G | v ∈ e ∧ IsPT (M ∪ e) ∧ ¬ e ⊆ insert v M} with hs
  rw [← sum_filter_add_sum_filter_not s (fun e => Bad r G e)]
  -- forbidden `r`-sets
  have hA : ∑ e ∈ s with Bad r G e, (n⁻¹) ^ #(e \ insert v M)
      ≤ (N - 1).choose (r - 1) * (n⁻¹ * (γ * n - (r - 1))) := by
    let f : Finset (ι × V) → ℝ := fun T =>
      if Bad r G (insert v T) then ∏ x ∈ T, wt M x else 0
    have hf0 : ∀ T, 0 ≤ f T := fun T => by
      simp only [f]; split_ifs
      · exact prod_nonneg fun x _ => wt_nonneg M x
      · exact le_rfl
    let Js := {J ∈ (univ.erase v.1).powersetCard (r - 1) | ¬ J ⊆ supp M}
    let s' := {T ∈ pts (α := V) (univ.erase v.1) | supp T ∈ Js}
    have b1 : ∑ e ∈ s with Bad r G e, (n⁻¹) ^ #(e \ insert v M)
        = ∑ T ∈ (s.filter (Bad r G)).image (fun e => e.erase v), f T := by
      rw [sum_image]
      · refine sum_congr rfl fun e he => ?_
        obtain ⟨h1, h2⟩ := mem_filter.mp he
        obtain ⟨-, h3, h4, -⟩ := mem_filter.mp h1
        rw [weight_eq h4]
        simp only [f]
        rw [insert_erase h3, ite_eq_left h2]
      · intro e he e' he' h
        have h1 := (mem_filter.mp (mem_filter.mp he).1).2.1
        have h2 := (mem_filter.mp (mem_filter.mp he').1).2.1
        simp only at h
        rw [← insert_erase h1, h, insert_erase h2]
    have b2 : (s.filter (Bad r G)).image (fun e => e.erase v) ⊆ s' := by
      intro T hT
      obtain ⟨e, he, rfl⟩ := mem_image.mp hT
      obtain ⟨h1, h2⟩ := mem_filter.mp he
      obtain ⟨-, h3, h4, h5⟩ := mem_filter.mp h1
      have heP : IsPT e := h4.mono subset_union_right
      have hvs : supp (e.erase v) ⊆ univ.erase v.1 := by
        intro i hi
        obtain ⟨y, hy⟩ := mem_supp.mp hi
        refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
        exact ne_of_mem_erase hy (heP _ (mem_of_mem_erase hy) _ h3 h)
      have hPT := heP.mono (erase_subset v e)
      refine mem_filter.mpr ⟨mem_pts.mpr ⟨hvs, hPT⟩, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hvs, ?_⟩, fun h => h5 fun x hx => ?_⟩⟩
      · rw [hPT.card_supp, card_erase_of_mem h3, h2.1]
      · by_cases hxv : x = v
        · exact hxv ▸ mem_insert_self _ _
        · obtain ⟨y, hy⟩ := mem_supp.mp (h (fst_mem_supp (mem_erase.mpr ⟨hxv, hx⟩)))
          have := h4 x (mem_union_right _ hx) _ (mem_union_left _ hy) rfl
          exact mem_insert_of_mem (this ▸ hy)
    have b3 : ∑ T ∈ s', f T = ∑ J ∈ Js, ∑ T ∈ full J, f T := by
      rw [← sum_fiberwise_of_maps_to (t := Js) (g := supp)
        (fun T hT => (mem_filter.mp hT).2)]
      refine sum_congr rfl fun J hJ => sum_congr ?_ fun _ _ => rfl
      have hJs := (mem_powersetCard.mp (mem_filter.mp hJ).1).1
      ext T
      simp only [full, mem_filter, mem_pts]
      constructor
      · rintro ⟨⟨⟨-, h2⟩, -⟩, h4⟩; exact ⟨⟨h4.subset, h2⟩, h4⟩
      · rintro ⟨⟨-, h2⟩, h4⟩; exact ⟨⟨⟨h4 ▸ hJs, h2⟩, h4 ▸ hJ⟩, h4⟩
    have hB0 : 0 ≤ n⁻¹ * (γ * n - (r - 1)) := mul_nonneg (by positivity) (by linarith)
    rw [b1]
    refine (sum_le_sum_of_subset_of_nonneg b2 fun T _ _ => hf0 T).trans ?_
    rw [b3]
    refine (sum_le_card_nsmul Js _ (n⁻¹ * (γ * n - (r - 1))) fun J hJ => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp hJ
      obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
      exact bad_weight_le (by omega) hG hd hγ hM h4 (fun h => (mem_erase.mp (h3 h)).1 rfl) h2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hB0
      refine (card_filter_le _ _).trans_eq ?_
      rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]
  -- forbidden pairs
  have hT : ∑ e ∈ s with ¬ Bad r G e, (n⁻¹) ^ #(e \ insert v M) ≤ ((N : ℝ) - 1) * n⁻¹ := by
    have c1 : ∀ e ∈ s.filter (fun e => ¬ Bad r G e), ∃ j ≠ v.1, e = {v, (j, v.2)} := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.mp he
      obtain ⟨h3, h4, -, -⟩ := mem_filter.mp h1
      rcases mem_host.mp h3 with ⟨i, j, x, hij, rfl⟩ | h
      · rcases mem_insert.mp h4 with rfl | h4
        · exact ⟨j, hij.symm, rfl⟩
        · rw [mem_singleton] at h4; subst h4
          exact ⟨i, hij, pair_comm _ _⟩
      · exact absurd h.2 h2
    have c2 : #(s.filter fun e => ¬ Bad r G e) ≤ N - 1 := by
      rw [hN, ← card_univ, ← card_erase_of_mem (mem_univ v.1)]
      refine (card_le_card fun e he => ?_).trans
        (card_image_le (f := fun j => ({v, (j, v.2)} : Finset (ι × V))))
      obtain ⟨j, hj, rfl⟩ := c1 e he
      exact mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩
    have c3 : ∀ e ∈ s.filter (fun e => ¬ Bad r G e), (n⁻¹) ^ #(e \ insert v M) = n⁻¹ := by
      intro e he
      have h5 := (mem_filter.mp (mem_filter.mp he).1).2.2.2
      obtain ⟨j, hj, rfl⟩ := c1 e he
      have hw : (j, v.2) ∉ insert v M := fun h => h5 (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact h)
      have : ({v, (j, v.2)} : Finset (ι × V)) \ insert v M = {(j, v.2)} := by
        rw [insert_sdiff_of_mem _ (mem_insert_self _ _), sdiff_eq_self_of_disjoint]
        exact disjoint_singleton_left.mpr hw
      rw [this, card_singleton, pow_one]
    rw [sum_congr rfl c3, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast c2
  -- the slack in the first bound pays for the pairs
  have hC : ((N : ℝ) - 1) ≤ (r - 1) * ((N - 1).choose (r - 1) : ℝ) := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    have h1 := Nat.add_one_mul_choose_eq m k
    have h2 : 1 ≤ m.choose k := Nat.choose_pos (by omega)
    rw [hm, hk]
    simp only [show m + 2 - 1 = m + 1 by omega, show k + 2 - 1 = k + 1 by omega]
    have h3 : m + 1 ≤ (k + 1) * (m + 1).choose (k + 1) := by nlinarith
    have h4 : ((m + 1 : ℕ) : ℝ) ≤ ((k + 1) * (m + 1).choose (k + 1) : ℕ) := by exact_mod_cast h3
    push_cast at h4 ⊢
    linarith
  have hfin : (N - 1).choose (r - 1) * (n⁻¹ * (γ * n - (r - 1)))
      = γ * (N - 1).choose (r - 1) - (r - 1) * ((N - 1).choose (r - 1) : ℝ) * n⁻¹ := by
    field_simp
  have := mul_le_mul_of_nonneg_right hC (inv_pos.mpr hn0).le
  linarith

/-- For a lift `g` of an edge, each other part has at most `rγn` vertices that spoil `g`. -/
theorem host_rho (hr : 2 ≤ r) (hG : IsUniform r G)
    (hd : MinCodegree r G ((1 - γ) * Fintype.card V)) {g : Finset (ι × V)} (hgr : #g = r)
    (hinj : ∀ a ∈ g, ∀ b ∈ g, a.2 = b.2 → a = b) (hgG : proj g ∈ G) (i : ι) :
    (#{y : V | ¬ Clean (host r G) (insert (i, y) g)} : ℝ) ≤ r * γ * Fintype.card V := by
  have hP : #(proj g) = r := hG _ hgG
  have h1 : ({y : V | ¬ Clean (host r G) (insert (i, y) g)} : Finset V)
      ⊆ proj g ∪ (proj g).biUnion fun a => nonNbr G ((proj g).erase a) := by
    intro y hy
    by_contra hcon
    rw [mem_union, mem_biUnion, not_or, not_exists] at hcon
    obtain ⟨hyP, hy2⟩ := hcon
    refine (mem_filter.mp hy).2 ?_
    intro e he hs
    rcases mem_host.mp he with ⟨k, l, x, hkl, rfl⟩ | ⟨-, h1, h2, h3⟩
    · have m1 : (k, x) ∈ insert (i, y) g := hs (by simp)
      have m2 : (l, x) ∈ insert (i, y) g := hs (by simp)
      have hx : ∀ j, (j, x) ∈ g → x ∈ proj g := fun j h => mem_image_of_mem Prod.snd h
      rcases mem_insert.mp m1 with a | a <;> rcases mem_insert.mp m2 with b | b
      · exact hkl (congrArg Prod.fst (a.trans b.symm))
      · have hxy : x = y := congrArg Prod.snd a
        exact hyP (hxy ▸ hx l b)
      · have hxy : x = y := congrArg Prod.snd b
        exact hyP (hxy ▸ hx k a)
      · exact hkl (congrArg Prod.fst (hinj _ a _ b rfl))
    · have hsub : proj e ⊆ insert y (proj g) := by
        have := proj_mono hs; rwa [proj_insert] at this
      have hye : y ∈ proj e := by
        by_contra hye
        have := (subset_insert_iff_of_notMem hye).mp hsub
        rw [eq_of_subset_of_card_le this (by omega)] at h3
        exact h3 hgG
      have hBs : (proj e).erase y ⊆ proj g := by
        rw [← subset_insert_iff]; exact hsub
      have hBc : #((proj e).erase y) = r - 1 := by rw [card_erase_of_mem hye, h2]
      have hc1 : #(proj g \ (proj e).erase y) = 1 := by
        rw [card_sdiff_of_subset hBs, hP, hBc]; omega
      obtain ⟨a, ha⟩ := card_eq_one.mp hc1
      have haP : a ∈ proj g := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
      have hE : (proj g).erase a = (proj e).erase y := by
        rw [← sdiff_singleton_eq_erase a, ← ha, Finset.sdiff_sdiff_eq_self hBs]
      refine hy2 a ⟨haP, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · rw [hE]; exact notMem_erase _ _
      · rw [hE, insert_erase hye]; exact h3
  have h2 : (#{y : V | ¬ Clean (host r G) (insert (i, y) g)} : ℝ)
      ≤ r + ∑ a ∈ proj g, (#(nonNbr G ((proj g).erase a)) : ℝ) := by
    have := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    rw [hP] at this
    exact_mod_cast this
  have h3 : ∑ a ∈ proj g, (#(nonNbr G ((proj g).erase a)) : ℝ)
      ≤ r * (γ * Fintype.card V - (r - 1)) := by
    refine (sum_le_card_nsmul _ _ _ fun a ha =>
      card_nonNbr (by omega) hG hd (by rw [card_erase_of_mem ha, hP])).trans_eq ?_
    rw [hP, nsmul_eq_mul]
  have h4 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

end Count
end OptimalExponent
