module

public import LinearCycles.Pruning

/-! Quantifying the total mass of removed steps at an individual vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel.Prune
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K : Kernel V}
  {U : Triple V} {τ : ℝ} {M N : Mask V}

def removed (K : Kernel V) (τ : ℝ) (T : Triple V) (a v : V) :=
  if bad K τ T a v then K a v else 0

theorem removed_sym (hk : Stochastic X K) (hu : Sym3 X U) :
    Sym X (removed K τ U) := by
  intro g a v
  simp only [removed,bad_sym hk hu,hk.inv]

theorem left_le (hk : Stochastic X K) (h : U ≤ full K) (a v : V) :
    left U a v ≤ K a v :=
  (sum_le_sum fun b _ => h a v b).trans_eq (congrFun (congrFun (left_full hk) a) v)

theorem right_le (hk : Stochastic X K) (h : U ≤ full K) (a v : V) :
    right U a v ≤ K a v :=
  (sum_le_sum fun b _ => h b a v).trans_eq (congrFun (congrFun (right_full hk) a) v)

theorem charge (hk : Stochastic X K) (h : U ≤ full K)
    (τ : ℝ) (a v : V) :
    τ/2 * removed K τ U a v ≤ (K a v - left U a v) + (K a v - right U a v) := by
  have h₁ := left_le hk h a v
  have h₂ := right_le hk h a v
  rw [removed]
  split
  next hh => rcases hh with h'|h' <;> linarith
  linarith

theorem charge_row (ht : VertexTransitive X) (hk : Stochastic X K) (hu : Sym3 X U)
    (h : U ≤ full K) (τ : ℝ) (a : V) :
    τ/2 * row (removed K τ U) a ≤ 2 * (1 - row (outer U) a) := by
  have hh := sum_le_sum (s := univ) (fun v _ => charge hk h τ a v)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hk.row] at hh
  change τ/2 * row (removed K τ U) a ≤ (1 - row (left U) a) + (1 - row (right U) a) at hh
  rwa [left_outer,right_mass hu ht,← two_mul] at hh

omit [Fintype V] in
theorem avail_le (h₀ : ∀ a v b, 0 ≤ U a v b) (M : Mask V) : available U M ≤ U := by
  intro a v b
  rw [available]; split
  · exact h₀ _ _ _
  exact le_rfl

theorem budget (hk : Stochastic X K) (hv : Valid X K τ U M)
    (hl : ∀ a, 1 - row (outer U) a ≤ τ^4) (a : V) :
    1 - row (outer (available U M)) a ≤ 2*τ^4 := by
  have hh := sum_le_sum (s := univ) fun b _ => hv.cap a b
  have he : ∑ b, two K a b = 1 := (conv_stochastic hk hk).row a
  rw [sum_sub_distrib,← mul_sum,he,mul_one] at hh
  have h := hl a
  unfold row at *
  linarith

theorem removed_bound (ht : VertexTransitive X) (hk : Stochastic X K)
    (hu : Sym3 X U) (h₀ : ∀ a v b, 0 ≤ U a v b) (h : U ≤ full K)
    (hv : Valid X K τ U M) (hl : ∀ a, 1 - row (outer U) a ≤ τ^4) (hp : 0 < τ)
    (a : V) :
    row (removed K τ (available U M)) a ≤ 8 * τ^3 ∧
    col (removed K τ (available U M)) a ≤ 8 * τ^3 := by
  have hi := avail_sym hu hv.inv
  have hc := charge_row ht hk hi ((avail_le h₀ M).trans h) τ a
  rw [← (removed_sym hk hi).balance ht a a,and_self]
  apply le_of_mul_le_mul_left _ hp
  linarith [budget hk hv hl a]

theorem left_keep (hk : Stochastic X K) (h : U ≤ full K) (a v : V)
    (hg : ¬bad K τ U a v) (hr : row (removed K τ U) v ≤ τ/2) :
    (1-τ) * K a v ≤ left (keep K τ U) a v := by
  have he (b : V) : U a v b ≤ keep K τ U a v b + K a v * removed K τ U v b := by
    by_cases hb : bad K τ U v b
    · rw [keep,ite_eq_left (show blocked K τ U a v b from Or.inr hb),zero_add,removed,ite_eq_left hb]
      exact h a v b
    simp [keep,blocked,removed,hg,hb]
  have hh := sum_le_sum (s := univ) fun b _ => he b
  rw [sum_add_distrib,← Finset.mul_sum] at hh
  have hl : (1-τ/2) * K a v ≤ left U a v := le_of_not_gt fun he => hg (Or.inl he)
  unfold left at *
  unfold row at hr
  linarith [mul_le_mul_of_nonneg_left hr (hk.nonneg a v)]

theorem right_keep (hk : Stochastic X K) (h : U ≤ full K) (v b : V)
    (hg : ¬bad K τ U v b) (hr : col (removed K τ U) v ≤ τ/2) :
    (1-τ) * K v b ≤ right (keep K τ U) v b := by
  have he (a : V) : U a v b ≤ keep K τ U a v b + removed K τ U a v * K v b := by
    by_cases ha : bad K τ U a v
    · rw [keep,ite_eq_left (show blocked K τ U a v b from Or.inl ha),zero_add,removed,ite_eq_left ha]
      exact h a v b
    simp [keep,blocked,removed,hg,ha]
  have hh := sum_le_sum (s := univ) fun a _ => he a
  rw [sum_add_distrib,← Finset.sum_mul] at hh
  have hl : (1-τ/2) * K v b ≤ right U v b := le_of_not_gt fun he => hg (Or.inr he)
  unfold right at *
  unfold col at hr
  linarith [mul_le_mul_of_nonneg_right hr (hk.nonneg v b)]

end LinearCycles.Kernel.Prune
end
