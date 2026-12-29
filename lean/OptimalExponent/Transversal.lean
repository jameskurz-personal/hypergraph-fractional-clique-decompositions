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
# Partial transversals and the alternating clean partition function

Vertices are pairs `(i, x)` with `i : ι` the part and `x : α` the position inside the part.
A partial transversal is a finite set of vertices with at most one vertex in each part.
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- A partial transversal has at most one vertex in each part. -/
def IsPT (T : Finset (ι × α)) : Prop := ∀ x ∈ T, ∀ y ∈ T, x.1 = y.1 → x = y

instance (T : Finset (ι × α)) : Decidable (IsPT T) := by unfold IsPT; infer_instance

/-- The set of parts that `T` meets. -/
def supp (T : Finset (ι × α)) : Finset ι := T.image Prod.fst

/-- `T` is clean for the forbidden family `F` if it contains no member of `F`. -/
def Clean (F : Finset (Finset (ι × α))) (T : Finset (ι × α)) : Prop := ∀ e ∈ F, ¬ e ⊆ T

instance (F : Finset (Finset (ι × α))) (T : Finset (ι × α)) : Decidable (Clean F T) := by
  unfold Clean; infer_instance

omit [DecidableEq α] in
theorem mem_supp {T : Finset (ι × α)} {i : ι} : i ∈ supp T ↔ ∃ y, (i, y) ∈ T := by
  simp [supp]

omit [DecidableEq α] in
theorem fst_mem_supp {T : Finset (ι × α)} {v : ι × α} (h : v ∈ T) : v.1 ∈ supp T :=
  mem_image_of_mem _ h

omit [DecidableEq α] in
@[simp] theorem supp_empty : supp (∅ : Finset (ι × α)) = ∅ := rfl

@[simp] theorem supp_insert (v : ι × α) (T : Finset (ι × α)) :
    supp (insert v T) = insert v.1 (supp T) := image_insert ..

@[simp] theorem supp_union (S T : Finset (ι × α)) : supp (S ∪ T) = supp S ∪ supp T :=
  image_union ..

omit [DecidableEq α] in
theorem supp_mono {S T : Finset (ι × α)} (h : S ⊆ T) : supp S ⊆ supp T := image_subset_image h

omit [DecidableEq ι] [DecidableEq α] in
theorem IsPT.mono {S T : Finset (ι × α)} (h : IsPT T) (hs : S ⊆ T) : IsPT S :=
  fun x hx y hy e => h x (hs hx) y (hs hy) e

omit [DecidableEq α] in
theorem IsPT.card_supp {T : Finset (ι × α)} (h : IsPT T) : #(supp T) = #T :=
  card_image_of_injOn fun x hx y hy e => h x hx y hy e

omit [DecidableEq ι] [DecidableEq α] in
theorem isPT_empty : IsPT (∅ : Finset (ι × α)) := by simp [IsPT]

theorem IsPT.union {S T : Finset (ι × α)} (hS : IsPT S) (hT : IsPT T)
    (hd : Disjoint (supp S) (supp T)) : IsPT (S ∪ T) := by
  intro x hx y hy e
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hS x hx y hy e
  · exact absurd (e ▸ fst_mem_supp hy) (disjoint_left.mp hd (fst_mem_supp hx))
  · exact absurd (e ▸ fst_mem_supp hx) (disjoint_left.mp hd (fst_mem_supp hy))
  · exact hT x hx y hy e

theorem IsPT.insert {T : Finset (ι × α)} (hT : IsPT T) {v : ι × α} (hv : v.1 ∉ supp T) :
    IsPT (insert v T) := by
  have : IsPT ({v} : Finset (ι × α)) := by simp [IsPT]
  rw [insert_eq]
  exact this.union hT (by simpa [supp] using hv)

omit [DecidableEq α] in
theorem notMem_of_supp {T : Finset (ι × α)} {v : ι × α} (hv : v.1 ∉ supp T) : v ∉ T :=
  fun h => hv (fst_mem_supp h)

/-- Disjoint supports: removing `T` from a transversal leaves disjoint support. -/
theorem IsPT.supp_sdiff {S T : Finset (ι × α)} (h : IsPT S) (hT : T ⊆ S) :
    Disjoint (supp (S \ T)) (supp T) := by
  rw [disjoint_left]
  intro i h1 h2
  obtain ⟨y, hy⟩ := mem_supp.mp h1
  obtain ⟨z, hz⟩ := mem_supp.mp h2
  have := h _ (sdiff_subset hy) _ (hT hz) rfl
  rw [this] at hy
  exact (mem_sdiff.mp hy).2 hz

variable [Fintype α]

/-- All partial transversals whose support lies in `U`. -/
def pts (U : Finset ι) : Finset (Finset (ι × α)) := {T ∈ (U ×ˢ univ).powerset | IsPT T}

theorem mem_pts {U : Finset ι} {T : Finset (ι × α)} : T ∈ pts U ↔ supp T ⊆ U ∧ IsPT T := by
  simp only [pts, mem_filter, mem_powerset, and_congr_left_iff]
  intro _
  constructor
  · intro h i hi
    obtain ⟨y, hy⟩ := mem_supp.mp hi
    exact (mem_product.mp (h hy)).1
  · intro h x hx
    exact mem_product.mpr ⟨h (fst_mem_supp hx), mem_univ _⟩

@[simp] theorem pts_empty : pts (∅ : Finset ι) = {(∅ : Finset (ι × α))} := by
  ext T
  simp only [mem_pts, subset_empty, mem_singleton]
  constructor
  · rintro ⟨h, _⟩; simpa [supp] using h
  · rintro rfl; exact ⟨rfl, isPT_empty⟩

/-- Split a sum over transversals according to the vertex in part `i`. -/
theorem sum_pts_insert {i : ι} {U : Finset ι} (hi : i ∉ U) (g : Finset (ι × α) → ℝ) :
    ∑ T ∈ pts (insert i U), g T
      = ∑ T ∈ pts U, g T + ∑ y : α, ∑ T ∈ pts U, g (insert (i, y) T) := by
  rw [← sum_filter_add_sum_filter_not (pts (insert i U)) (fun T => i ∉ supp T)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_filter, mem_pts]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(subset_insert_iff_of_notMem h3).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (subset_insert _ _), h2⟩, fun h => hi (h1 h)⟩
  · rw [← sum_product']
    symm
    refine sum_nbij (fun a => insert (i, a.1) a.2) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨y, T⟩ h
      simp only [mem_product, mem_univ, true_and, mem_pts] at h
      have h3 : i ∉ supp T := fun h' => hi (h.1 h')
      simp only [mem_filter, mem_pts, supp_insert]
      exact ⟨⟨insert_subset_insert _ h.1, h.2.insert h3⟩, by simp⟩
    · rintro ⟨y, T⟩ h ⟨y', T'⟩ h' e
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe,
        mem_pts] at h h' e
      have h3 : i ∉ supp T := fun k => hi (h.1 k)
      have h3' : i ∉ supp T' := fun k => hi (h'.1 k)
      have hy : y = y' := by
        have : (i, y) ∈ insert (i, y') T' := e ▸ mem_insert_self _ _
        rcases mem_insert.mp this with k | k
        · exact congrArg Prod.snd k
        · exact absurd (fst_mem_supp k) h3'
      subst hy
      have := congrArg (fun S => S.erase (i, y)) e
      simp only [erase_insert (notMem_of_supp (v := (i, y)) h3),
        erase_insert (notMem_of_supp (v := (i, y)) h3')] at this
      rw [this]
    · intro T hT
      simp only [mem_pts, not_not, coe_filter, Set.mem_ofPred_eq] at hT
      obtain ⟨⟨h1, h2⟩, h3⟩ := hT
      obtain ⟨y, hy⟩ := mem_supp.mp h3
      refine ⟨(y, T.erase (i, y)), ?_, insert_erase hy⟩
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe, mem_pts]
      refine ⟨fun j hj => ?_, h2.mono (erase_subset _ _)⟩
      obtain ⟨z, hz⟩ := mem_supp.mp hj
      rcases mem_insert.mp (h1 (fst_mem_supp (erase_subset _ _ hz))) with k | k
      · refine absurd (h2 _ (erase_subset _ _ hz) _ hy k) (ne_of_mem_erase hz)
      · exact k

/-- Transversals containing a fixed `f` correspond to transversals off the support of `f`. -/
theorem sum_pts_superset {f : Finset (ι × α)} {U : Finset ι} (hf : f ∈ pts U)
    (g : Finset (ι × α) → ℝ) :
    ∑ T ∈ pts U with f ⊆ T, g (T \ f) = ∑ T ∈ pts (U \ supp f), g T := by
  obtain ⟨hfU, hfP⟩ := mem_pts.mp hf
  refine sum_nbij' (fun T => T \ f) (fun T => T ∪ f) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro T hT
    simp only [mem_filter, mem_pts] at hT
    refine mem_pts.mpr ⟨fun i hi => mem_sdiff.mpr ⟨hT.1.1 (supp_mono sdiff_subset hi), ?_⟩,
      hT.1.2.mono sdiff_subset⟩
    exact disjoint_left.mp (hT.1.2.supp_sdiff hT.2) hi
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_pts.mp hT
    refine mem_filter.mpr ⟨mem_pts.mpr ⟨?_, h2.union hfP ?_⟩, subset_union_right⟩
    · rw [supp_union]; exact union_subset (h1.trans sdiff_subset) hfU
    · exact disjoint_of_subset_left h1 sdiff_disjoint
  · intro T hT
    exact sdiff_union_of_subset (mem_filter.mp hT).2
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_pts.mp hT
    refine union_sdiff_cancel_right (disjoint_left.mpr fun x hx hx' => ?_)
    exact (mem_sdiff.mp (h1 (fst_mem_supp hx))).2 (fst_mem_supp hx')

/-- The alternating clean partition function
`Z_F(M, U) = ∑ (-p)^|T|`, over partial transversals `T` supported in `U` with `M ∪ T` clean. -/
def Z (F : Finset (Finset (ι × α))) (p : ℝ) (M : Finset (ι × α)) (U : Finset ι) : ℝ :=
  ∑ T ∈ pts U, if Clean F (M ∪ T) then (-p) ^ #T else 0

omit [DecidableEq ι] [DecidableEq α] [Fintype α] in
theorem Clean.mono {F : Finset (Finset (ι × α))} {S T : Finset (ι × α)} (h : Clean F T)
    (hs : S ⊆ T) : Clean F S := fun e he hc => h e he (hc.trans hs)

omit [DecidableEq ι] [DecidableEq α] [Fintype α] in
theorem Clean.anti {F F' : Finset (Finset (ι × α))} {T : Finset (ι × α)} (h : Clean F T)
    (hs : F' ⊆ F) : Clean F' T := fun e he => h e (hs he)

@[simp] theorem Z_empty (F : Finset (Finset (ι × α))) (p : ℝ) (M : Finset (ι × α)) :
    Z F p M ∅ = if Clean F M then 1 else 0 := by simp [Z]

theorem Z_of_not_clean {F : Finset (Finset (ι × α))} {p : ℝ} {M : Finset (ι × α)}
    (h : ¬ Clean F M) (U : Finset ι) : Z F p M U = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun hc => h (hc.mono subset_union_left)

/-- Peeling off one part. -/
theorem Z_insert_part (F : Finset (Finset (ι × α))) (p : ℝ) {M : Finset (ι × α)} {i : ι}
    {U : Finset ι} (hi : i ∉ U) :
    Z F p M (insert i U) = Z F p M U - p * ∑ y : α, Z F p (insert (i, y) M) U := by
  unfold Z
  rw [sum_pts_insert hi, sub_eq_add_neg, ← neg_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have h3 : (i, y) ∉ T := notMem_of_supp fun h => hi ((mem_pts.mp hT).1 h)
  rw [union_insert, insert_union, card_insert_of_notMem h3, pow_succ']
  split_ifs <;> simp

/-- The effect of forbidding one more set `e`. -/
theorem Z_insert_forbidden (A : Finset (Finset (ι × α))) (p : ℝ) (N : Finset (ι × α))
    (U : Finset ι) (e : Finset (ι × α)) :
    Z A p N U - Z (insert e A) p N U =
      if e \ N ∈ pts U then
        (-p) ^ #(e \ N) * Z A p (N ∪ (e \ N)) (U \ supp (e \ N)) else 0 := by
  have key : Z A p N U - Z (insert e A) p N U
      = ∑ T ∈ pts U with e \ N ⊆ T, if Clean A (N ∪ T) then (-p) ^ #T else 0 := by
    unfold Z
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    have h1 : Clean (insert e A) (N ∪ T) ↔ ¬ e \ N ⊆ T ∧ Clean A (N ∪ T) := by
      simp [Clean, sdiff_le_iff]
    by_cases h2 : e \ N ⊆ T <;> by_cases h3 : Clean A (N ∪ T) <;> simp [h1, h2, h3]
  rw [key]
  split_ifs with hf
  · unfold Z
    rw [mul_sum, ← sum_pts_superset hf
      (fun T => (-p) ^ #(e \ N) * if Clean A (N ∪ (e \ N) ∪ T) then (-p) ^ #T else 0)]
    refine sum_congr rfl fun T hT => ?_
    have hs := (mem_filter.mp hT).2
    rw [union_assoc, union_sdiff_of_subset hs, mul_ite, mul_zero, ← pow_add,
      ← card_sdiff_add_card_eq_card hs, add_comm]
  · refine sum_eq_zero fun T hT => absurd ?_ hf
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    obtain ⟨h3, h4⟩ := mem_pts.mp h1
    exact mem_pts.mpr ⟨(supp_mono h2).trans h3, h4.mono h2⟩

end OptimalExponent
