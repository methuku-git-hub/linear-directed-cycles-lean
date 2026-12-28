module

public import LinearCycles.Centers

/-! Splitting the endpoint weights in exact proportions among the sampled
centers. The zero total case is handled without cancellation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

def share (T : Triple V) (Z : Finset V) (a i b : V) : ℝ :=
  (outer T a b / (∑ j ∈ Z, T a j b)) * T a i b

theorem share_nonneg (h : Pruned X K τ T R) (a i b : V) :
    0 ≤ share T Z a i b :=
  mul_nonneg (div_nonneg (sum_nonneg (fun j _ => h.nonneg a j b))
    (sum_nonneg (fun j _ => h.nonneg a j b))) (h.nonneg _ _ _)

theorem sample_positive (c : Centers K D τ B T R X Z) (hb : 0 < B) (hτ : τ^2 < 1)
    {a b : V} (h : 0 < outer T a b) : 0 < ∑ i ∈ Z, T a i b := by
  have hl := (abs_le.mp (c.triples a b)).1
  apply pos_of_mul_pos_right _ hb.le
  linarith [mul_lt_mul_of_pos_right hτ h]

theorem share_sum (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hb : 0 < B) (hτ : τ^2 < 1) (a b : V) :
    ∑ i ∈ Z, share T Z a i b = outer T a b := by
  unfold share
  rw [← Finset.mul_sum]
  have hn : 0 ≤ outer T a b := sum_nonneg (fun i _ => h.nonneg _ _ _)
  rcases hn.eq_or_lt with e|e
  · rw [← e,zero_div,zero_mul]
  exact div_mul_cancel₀ _ (sample_positive c hb hτ e).ne'

def Within (ε B x y : ℝ) := (1-ε)*B*x ≤ y ∧ y ≤ (1+ε)*B*x

theorem Within.add_sum {α : Type} {s : Finset α} {ε : ℝ} {f g : α → ℝ}
    (h : ∀ i ∈ s, Within ε B (f i) (g i)) :
    Within ε B (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Within,Finset.mul_sum,Finset.mul_sum]
  exact ⟨sum_le_sum (fun i hi => (h i hi).1),sum_le_sum (fun i hi => (h i hi).2)⟩

theorem share_bound (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hb : 0 < B) (hτ : τ^2 ≤ 1/2) (a i b : V) :
    Within (2*τ^2) B (T a i b) (share T Z a i b) := by
  have hn := h.nonneg a i b
  rcases hn.eq_or_lt with he|he
  · simp [Within,share,← he]
  have ho : 0 < outer T a b := he.trans_le
    (single_le_sum (fun j _ => h.nonneg a j b) (mem_univ i))
  have hp := sample_positive c hb (by linarith) ho
  obtain ⟨hl,hu⟩ := abs_le.mp (c.triples a b)
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-2*τ^2 by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+2*τ^2 by positivity)
  unfold Within share
  constructor
  · apply mul_le_mul_of_nonneg_right _ hn
    rw [le_div_iff₀ hp]
    linarith [mul_nonneg (sq_nonneg τ) ho.le,mul_nonneg (sq_nonneg (τ^2)) ho.le]
  apply mul_le_mul_of_nonneg_right _ hn
  rw [div_le_iff₀ hp]
  have hh := mul_nonneg (mul_nonneg (sq_nonneg τ)
    (show 0 ≤ 1 - 2*τ^2 by linarith)) ho.le
  linarith

theorem share_left (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hb : 0 < B) (hτ : τ^2 ≤ 1/2) (a i : V) :
    Within (2*τ^2) B (left T a i) (left (share T Z) a i) :=
  Within.add_sum (fun b _ => share_bound c h hb hτ a i b)

theorem share_right (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hb : 0 < B) (hτ : τ^2 ≤ 1/2) (i b : V) :
    Within (2*τ^2) B (right T i b) (right (share T Z) i b) :=
  Within.add_sum (fun a _ => share_bound c h hb hτ a i b)

end LinearCycles.Kernel
end
