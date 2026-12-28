module

public import LinearCycles.CutScore

/-! The reverse mass of eligible representatives of a vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

def missing (K : Kernel V) (D : ℝ) (R : Digraph V) (a v : V) :=
  ∑ j, if Excluded K D R a v j then two K v j else 0

def loss (K : Kernel V) (D : ℝ) (R : Digraph V) (a v j : V) :=
  if Excluded K D R a v j then K a v * two K v j else 0

theorem loss_sym (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) :
    Sym3 X (loss K D R) := by
  have h₂ : Sym X (two K) := (conv_stochastic hk hk).inv
  have hq := Q_stochastic hk
  intro g a v b
  have e : Excluded K D R (g.toEquiv a) (g.toEquiv v) (g.toEquiv b) ↔
      Excluded K D R a v b := by simp only [Excluded,h₂ g,hq.inv,hk.inv,h.inv_steps]
  simp only [loss,e,hk.inv,h₂ g]

theorem excluded_total (ht : VertexTransitive X) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) {ξ : ℝ} (hd : 0 < D) (he : ∀ a, badMiddle K D a ≤ ξ) (v : V) :
    (∑ a, K a v * missing K D R a v) ≤ 2*ξ + 16*τ^3 := by
  have e : ∑ a, K a v * missing K D R a v = row (right (loss K D R)) v := by
    unfold row right missing
    rw [sum_comm (s := univ) (f := fun j a => loss K D R a v j)]
    simp only [loss,Finset.mul_sum,mul_ite,mul_zero]
  rw [e,right_mass (loss_sym h hk) ht]
  have hf := (h.loss v).1
  have hq := mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)
  have hh := add_le_add (cheap_representation hk hd he v) hq
  refine le_trans ?_ (hh.trans_eq (by ring))
  unfold row outer excess
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  let E := fun i => K v i * two K i j > 4*D⁻¹*Q K v j
  have hb : 0 ≤ ∑ i, if E i then K v i * two K i j else 0 := by
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (hk.nonneg _ _) ((conv_stochastic hk hk).nonneg _ _)
    exact le_rfl
  by_cases hr : R v j
  · simp only [loss,Excluded,hr,true_or,ite_true]
    exact (cube_le_Q hk v j).trans (le_add_of_nonneg_left hb)
  simp only [loss,Excluded,hr,false_or,ite_false,mul_zero,add_zero,le_refl]

def reps (K : Kernel V) (D : ℝ) (R : Digraph V) (v : V) :=
  univ.filter fun a => K a v ≠ 0 ∧ missing K D R a v < 1/1000

def reverseMass (K : Kernel V) (D : ℝ) (R : Digraph V) (v : V) :=
  ∑ a ∈ reps K D R v, K a v

theorem reps_mass (ht : VertexTransitive X) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) {ξ : ℝ} (hd : 0 < D) (he : ∀ a, badMiddle K D a ≤ ξ)
    (hs : 2*ξ + 16*τ^3 ≤ 1/10^5) (v : V) :
    99/100 ≤ reverseMass K D R v := by
  have hn (a : V) : 0 ≤ missing K D R a v := by
    apply sum_nonneg
    intro i _
    split
    · exact (conv_stochastic hk hk).nonneg _ _
    exact le_rfl
  have hb (a : V) : K a v ≤
      (if K a v ≠ 0 ∧ missing K D R a v < 1/1000 then K a v else 0) +
      1000 * (K a v * missing K D R a v) := by
    by_cases hz : K a v = 0
    · simp [hz]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (mul_nonneg (hk.nonneg _ _) (hn a)))
    next hh =>
      have h₁ : 1/1000 ≤ missing K D R a v := le_of_not_gt fun he => hh ⟨hz,he⟩
      linarith [mul_le_mul_of_nonneg_left h₁ (hk.nonneg a v)]
  have hu := sum_le_sum (s := univ) (fun a _ => hb a)
  rw [hk.col,sum_add_distrib,← mul_sum] at hu
  rw [reverseMass,reps,sum_filter]
  linarith [excluded_total ht h hk hd he v]

end LinearCycles.Kernel
end
