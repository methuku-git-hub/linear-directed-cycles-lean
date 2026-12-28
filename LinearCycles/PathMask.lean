module

public import LinearCycles.TurnPaths
public import LinearCycles.CenterTriples

/-! Exclude endpoint pairs that lose more than half their mass. Invariance turns the global loss into the same estimate in every row. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune
namespace Paths
variable (P : Paths X K A)

def rejected : Mask V := fun u _ v => P.total u v < K u v / 2

theorem symmetry : Invariant X P.rejected := by
  intro g a j b
  simp only [rejected,total,P.st.inv g,P.invariant g]

def rowLoss (a : V) := ∑ b, (K a b - P.total a b)

theorem uniform_rows (ht : VertexTransitive X) (a b : V) : P.rowLoss a = P.rowLoss b := by
  obtain ⟨g,rfl⟩ := ht a b
  exact Fintype.sum_equiv g.toEquiv _ _ fun z => by simp only [total,P.st.inv g,P.invariant g]

theorem row_identity (ht : VertexTransitive X) (a : V) :
    P.loss = (Fintype.card V:ℝ) * P.rowLoss a := by
  change ∑ b, P.rowLoss b = _
  rw [sum_congr rfl (fun b (_ : b ∈ univ) => P.uniform_rows ht b a)]
  simp

theorem mask_bound (ht : VertexTransitive X) (P : Paths X (two K) A)
    (hh : 2*P.loss ≤ (Fintype.card V:ℝ)*b) (a : V) : excludedMass K P.rejected a ≤ b := by
  have hV : 0 < (Fintype.card V:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  have hu : 2*P.rowLoss a ≤ b := by
    rw [P.row_identity ht a,mul_left_comm] at hh
    exact le_of_mul_le_mul_left hh hV
  refine le_trans ?_ hu
  rw [rowLoss,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases he : P.total a v < two K a v / 2
  · simp only [rejected,he,↓reduceIte]
    exact (show two K a v ≤ 2*(two K a v - P.total a v) by linarith)
  simp only [rejected,he,↓reduceIte,sum_const_zero]
  linarith only [P.total_le a v]

end Paths

end LinearCycles.Sampling
end
