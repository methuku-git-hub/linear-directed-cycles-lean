module

public import LinearCycles.Shares

/-! A balanced weighted digraph on the sampled centers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

def mass (T : Triple V) (e : V) := row (outer T) e
def volume (T : Triple V) (Z : Finset V) (i : V) := row (right (share T Z)) i

def arcWeight (T : Triple V) (Z : Finset V) (e : V) (i j : V) :=
  conv (right (share T Z)) (left (share T Z)) i j / mass T e

theorem mass_le_one (hk : Stochastic X K) (h : Pruned X K τ T R) (e : V) :
    mass T e ≤ 1 := by
  have h₂ : ∑ b, two K e b = 1 := (conv_stochastic hk hk).row e
  rw [← h₂]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro v _
  rcases h.discrete e v b with h'|h'
  · rw [h']; exact mul_nonneg (hk.nonneg _ _) (hk.nonneg _ _)
  exact h'.le

theorem mass_positive (h : Pruned X K τ T R) (hs : τ ≤ 1/4) (e : V) :
    0 < mass T e :=
  lt_of_lt_of_le (by linarith : 0 < 1 - 2*τ) (h.mass e)

theorem volume_eq (i : V) : volume T Z i = col (left (share T Z)) i := sum_comm

theorem incoming_sum (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hb : 0 < B) (hs : τ^2 < 1) (e v : V) :
    ∑ i ∈ Z, right (share T Z) i v = mass T e := by
  unfold right
  rw [sum_comm]
  simp_rw [share_sum c h hb hs]
  exact (h.inv.outer.balance ht e v).symm

theorem outgoing_sum (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hb : 0 < B) (hs : τ^2 < 1) (e v : V) :
    ∑ i ∈ Z, left (share T Z) v i = mass T e := by
  unfold left
  rw [sum_comm]
  simp_rw [share_sum c h hb hs]
  exact h.inv.outer.rows ht v e

theorem total_volume (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hb : 0 < B) (hs : τ^2 < 1) (e : V) :
    ∑ i ∈ Z, volume T Z i = Fintype.card V * mass T e := by
  unfold volume row
  rw [sum_comm]
  simp_rw [incoming_sum ht c h hb hs e]
  simp

theorem volume_bound (ht : VertexTransitive X) (hk : Stochastic X K)
    (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/4) (i : V) :
    (1-4*τ)*B ≤ volume T Z i ∧ volume T Z i ≤ (1+4*τ)*B := by
  have hw : Within (2*τ^2) B (row (right T) i) (volume T Z i) :=
    Within.add_sum fun b _ => share_right c h hb (by nlinarith) i b
  rw [right_mass h.inv ht,Within] at hw
  have hl := mul_le_mul_of_nonneg_left (h.mass i)
    (mul_nonneg (show 0 ≤ 1-2*τ^2 by nlinarith) hb.le)
  have hu := mul_le_mul_of_nonneg_left (mass_le_one (Q_stochastic hk) h i)
    (show 0 ≤ (1+2*τ^2)*B by positivity)
  unfold mass at hu
  constructor
  · refine le_trans ?_ (hl.trans hw.1)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hp 3]) hb.le
  refine hw.2.trans (hu.trans ?_)
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hb.le

theorem weight_nonnegative (h : Pruned X K τ T R) (hs : τ ≤ 1/4) (e i j : V) :
    0 ≤ arcWeight T Z e i j := by
  refine div_nonneg (sum_nonneg ?_) (mass_positive h hs e).le
  intro v _
  exact mul_nonneg (sum_nonneg fun _ _ => share_nonneg h _ _ _)
    (sum_nonneg fun _ _ => share_nonneg h _ _ _)

theorem exact_balance (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/4) (e i : V) :
    (∑ j ∈ Z, arcWeight T Z e i j) = volume T Z i ∧
    (∑ j ∈ Z, arcWeight T Z e j i) = volume T Z i := by
  have hm := (mass_positive h hs e).ne'
  have hτ : τ^2 < 1 := by nlinarith
  constructor
  · unfold arcWeight conv
    rw [← sum_div,sum_comm]
    simp_rw [← Finset.mul_sum,outgoing_sum ht c h hb hτ e]
    rw [← sum_mul,mul_div_cancel_right₀ _ hm]
    rfl
  unfold arcWeight conv
  rw [← sum_div,sum_comm]
  simp_rw [← sum_mul,incoming_sum ht c h hb hτ e]
  rw [← Finset.mul_sum,mul_div_cancel_left₀ _ hm,volume_eq]
  rfl

end LinearCycles.Kernel
end
