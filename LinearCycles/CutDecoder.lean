module

public import LinearCycles.SparseCode
public import LinearCycles.CutWeight

/-! A decoder fixed before the cut is chosen. The ratio in a signal is
computed from the kernel and the sampled centers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z S : Finset V}

def decoder (K : Kernel V) (D B : ℝ) (R : Digraph V) (Z : Finset V)
    (T : Triple V) (e : V) : Record.Decoder V where
  h v a := if a ∈ reps K D R v then repWeight K D R a v else 0
  f := follows T Z e
  r v a j := if a ∈ reps K D R v ∧ j ∈ eligible K D R Z a v then
    repWeight K D R a v * probAt K Z B v j else 0

omit [Fintype V] in
theorem colors_subset (S : Finset V) (d : Prop) (Z : Finset V) : colors S d Z ⊆ Z :=
  filter_subset _ _

def cutSlot (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/4)
    (e : V) (S : Finset V) (d : V → Prop) (a : V) : Record.Minority V where
  f := follows T Z e a
  G := colors S (¬d a) Z
  d := d a
  nonneg := following_nonneg h hs e a
  small := (sum_le_sum_of_subset_of_nonneg (colors_subset _ _ _)
    (fun j _ _ => following_nonneg h hs e a j)).trans_eq (following_law ht c h hb hp hs e a)

theorem opposite_score (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hs : τ^2 < 1) (hS : S ⊆ Z) (v : V) (d : Prop) :
    Record.opposite d (score K Z B v S) = score K Z B v (colors S (¬d) Z) := by
  by_cases hd : d
  · have he : colors S (¬d) Z = Z \ S := by ext; simp [colors,hd]
    rw [he,Record.opposite,ite_eq_left hd]
    linarith [score_compl c hk hs v hS]
  have he : colors S (¬d) Z = S := by
    ext i
    simp only [colors,mem_filter,hd,not_false_eq_true,iff_true]
    exact ⟨And.right,fun hi => ⟨hS hi,hi⟩⟩
  rw [he,Record.opposite,ite_eq_right hd]

theorem score_loss (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hb : 0 < B) (hs : τ^2 < 1)
    (v : V) {J G : Finset V} (hJ : J ⊆ Z) (hG : G ⊆ Z)
    (he : 995/1000 ≤ score K Z B v J) :
    |score K Z B v (G ∩ J) - score K Z B v G| ≤ 1/200 := by
  have h₁ : score K Z B v (G ∩ J) ≤ score K Z B v G :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => score_nonneg hk hb _ _ _)
  have hu := (score_range c hk hb hs v (union_subset hG hJ)).2
  have hh : score K Z B v (G ∪ J) + score K Z B v (G ∩ J) =
      score K Z B v G + score K Z B v J := sum_union_inter
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem weighted_score (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6) (hS : S ⊆ Z)
    (hd : 0 < D) (v a : V) (hr : 99/100 ≤ reverseMass K D R v)
    (ha : a ∈ reps K D R v) (e : V) (d : Prop) :
    let U := decoder K D B R Z T e
    let w := U.h v a
    let Y := ∑ j ∈ colors S (¬d) Z, U.r v a j
    Y ≤ w ∧ |Y - Record.opposite d (score K Z B v S) * w| ≤ w / 200 := by
  intro U w Y
  let J := eligible K D R Z a v
  let G := colors S (¬d) Z
  have hJ : J ⊆ Z := filter_subset _ _
  have hG : G ⊆ Z := colors_subset _ _ _
  have ht : τ^2 < 1 := by nlinarith
  have hw : 0 ≤ w := by simpa [w,U,decoder,ha] using (repWeight_pos hk hd hr ha).le
  have hY : Y = w * score K Z B v (G ∩ J) := by
    have hi : G ∩ J = G.filter fun j => j ∈ J := filter_mem_eq_inter.symm
    rw [hi,score,Finset.mul_sum,sum_filter]
    simp only [Y,w,U,decoder,ha,true_and,ite_true,G,J]
  rw [hY,opposite_score c hk ht hS,mul_comm (score K Z B v G),← mul_sub,abs_mul,
    abs_of_nonneg hw]
  exact ⟨mul_le_of_le_one_right hw (score_range c hk hb ht v (inter_subset_left.trans hG)).2,
    (mul_le_mul_of_nonneg_left (score_loss c hk hb ht v hJ hG
      (eligible_score c hk hb hp hs ha)) hw).trans_eq (by ring)⟩

end LinearCycles.Kernel
end
