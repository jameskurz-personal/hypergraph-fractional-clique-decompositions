module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import OptimalExponent.Fixing

/-!
# Uniform hypergraphs, codegrees, cliques and fractional decompositions

An `r`-graph on the finite vertex set `V` is a finite set of `r`-element subsets of `V`.
-/

@[expose] public section
noncomputable section
namespace OptimalExponent
open Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge of `G` has exactly `r` vertices. -/
def IsUniform (r : ℕ) (G : Finset (Finset V)) : Prop := ∀ e ∈ G, #e = r

/-- The number of edges of `G` that contain `S`. -/
def degree (G : Finset (Finset V)) (S : Finset V) : ℕ := #{e ∈ G | S ⊆ e}

/-- The minimum codegree condition `δ_{r-1}(G) ≥ d`. -/
def MinCodegree (r : ℕ) (G : Finset (Finset V)) (d : ℝ) : Prop :=
  ∀ S : Finset V, #S = r - 1 → d ≤ degree G S

/-- `Q` is the vertex set of a copy of `K_q^(r)` in `G`. -/
def IsClique (r q : ℕ) (G : Finset (Finset V)) (Q : Finset V) : Prop :=
  #Q = q ∧ ∀ e ⊆ Q, #e = r → e ∈ G

variable [Fintype V]

/-- A fractional `K_q^(r)`-decomposition: nonnegative weights on the `q`-cliques of `G` for which
the cliques through each edge have total weight one. -/
def FracDecomposable (r q : ℕ) (G : Finset (Finset V)) : Prop :=
  ∃ w : Finset V → ℝ, (∀ Q, 0 ≤ w Q) ∧ (∀ Q, ¬ IsClique r q G Q → w Q = 0) ∧
    ∀ e ∈ G, ∑ Q with e ⊆ Q, w Q = 1

/-- **Lemma 4** (Delcourt, Lesgourgues, Postle, arXiv:2510.07225, Corollary 2.6). Weights on the
`rq`-cliques of `G` with all edge loads in `[1-η, 1]`, `η = 1 / C(rq, r)`, can be converted into a
fractional `K_q^(r)`-decomposition. -/
theorem fixing {q r : ℕ} (hr : 2 ≤ r) (hqr : r < q) {G : Finset (Finset V)}
    (hG : IsUniform r G) (Φ : Finset V → ℝ) (h0 : ∀ K, 0 ≤ Φ K)
    (hc : ∀ K, ¬ IsClique r (r * q) G K → Φ K = 0)
    (h1 : ∀ e ∈ G, 1 - ((r * q).choose r : ℝ)⁻¹ ≤ ∑ K with e ⊆ K, Φ K)
    (h2 : ∀ e ∈ G, ∑ K with e ⊆ K, Φ K ≤ 1) : FracDecomposable r q G := by
  classical
  set η : ℝ := ((r * q).choose r : ℝ)⁻¹ with hη
  have hη1 : 0 < 1 - η := by
    have hrq : r * 1 < r * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have : 1 < (r * q).choose r := by
      have := Nat.choose_le_choose r (show r + 1 ≤ r * q by omega)
      rw [Nat.choose_succ_self_right] at this; omega
    have : (1 : ℝ) < ((r * q).choose r : ℝ) := by exact_mod_cast this
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ this)
  set load : Finset V → ℝ := fun e => ∑ K with e ⊆ K, Φ K with hl
  have hR := fun K (hK : IsClique r (r * q) G K) =>
    realise_loads hr hqr hK.1 (fun g => (1 - η) / load g)
      (fun g hg hgr => by
        have a := h1 g (hK.2 g hg hgr); have b := h2 g (hK.2 g hg hgr)
        exact (le_div_iff₀ (hη1.trans_le a)).mpr (mul_le_of_le_one_right hη1.le b))
      (fun g hg hgr => by
        have a := h1 g (hK.2 g hg hgr)
        exact (div_le_one (hη1.trans_le a)).mpr a)
  choose! u hu0 hu using hR
  refine ⟨fun Q => (1 - η)⁻¹ * ∑ K, Φ K * if Q ∈ K.powersetCard q then u K Q else 0,
    fun Q => ?_, fun Q hQ => ?_, fun e he => ?_⟩
  · refine mul_nonneg (by positivity) (sum_nonneg fun K _ => ?_)
    by_cases hK : IsClique r (r * q) G K
    · refine mul_nonneg (h0 K) ?_
      split_ifs
      · exact hu0 K hK Q
      · exact le_rfl
    · rw [hc K hK, zero_mul]
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun K _ => ?_)
    by_cases hK : IsClique r (r * q) G K
    · split_ifs with h
      · obtain ⟨a, b⟩ := mem_powersetCard.mp h
        exact absurd ⟨b, fun e he => hK.2 e (he.trans a)⟩ hQ
      · rw [mul_zero]
    · rw [hc K hK, zero_mul]
  · rw [← mul_sum, sum_comm]
    have hle : 0 < load e := hη1.trans_le (h1 e he)
    have e1 : ∀ K, ∑ Q with e ⊆ Q, (Φ K * if Q ∈ K.powersetCard q then u K Q else 0)
        = if e ⊆ K then Φ K * ((1 - η) / load e) else 0 := by
      intro K
      by_cases hK : IsClique r (r * q) G K
      · rw [← mul_sum, ← sum_filter, filter_filter]
        split_ifs with heK
        · rw [← hu K hK e heK (hG e he)]
          congr 1
          refine sum_congr ?_ fun _ _ => rfl
          ext Q; simp only [mem_filter, mem_univ, true_and]; tauto
        · refine mul_eq_zero_of_right _ (sum_eq_zero fun Q hQ => absurd ?_ heK)
          obtain ⟨-, a, b⟩ := mem_filter.mp hQ
          exact a.trans (mem_powersetCard.mp b).1
      · simp [hc K hK]
    rw [sum_congr rfl fun K _ => e1 K, ← sum_filter, ← sum_mul]
    change (1 - η)⁻¹ * (load e * ((1 - η) / load e)) = 1
    field_simp

end OptimalExponent
