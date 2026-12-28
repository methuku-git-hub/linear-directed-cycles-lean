module

public import LinearCycles.TurnSum

/-! First moments for a turn separate into its two endpoint marginals. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {p : ℝ} {J : Arc V → V → ℝ} {F : Triple V} {A B' : Kernel V}

def tally (p : ℝ) (J : Arc V → V → ℝ) (F : Triple V) (q : Turn V) : ℝ :=
  4*p^2 * ∑ u, ∑ v, J q.1 u * J q.2 v * F u q.1.2 v

structure Marginals (Z : Finset V) (W : Kernel V)
    (J : Arc V → V → ℝ) (A B' : Kernel V) : Prop where
  nonneg : ∀ e v, 0 ≤ J e v
  norm : ∀ e, (∑ v, J e v) = W e.1 e.2
  fst : ∀ j u, ∑ i ∈ Z, J (i,j) u = A u j
  snd : ∀ j v, ∑ k ∈ Z, J (j,k) v = B' j v

variable (h : Marginals Z W J A B')
include h

theorem tally_pos (p : ℝ) (hf : ∀ u j v, 0 ≤ F u j v) (q : Turn V) :
    0 ≤ tally p J F q := mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
        (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) (hf _ _ _))

theorem tally_next (p : ℝ) (F : Triple V) (e : Arc V) :
    ∑ k ∈ Z, tally p J F (e,(e.2,k)) =
    4*p^2 * ∑ u, J e u * ∑ v, B' e.2 v * F u e.2 v := by
  simp only [tally,← Finset.mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,h.snd,mul_assoc]

theorem tally_prev (p : ℝ) (F : Triple V) (e : Arc V) :
    ∑ i ∈ Z, tally p J F ((i,e.1),e) =
    4*p^2 * ∑ v, J e v * ∑ u, A u e.1 * F u e.1 v := by
  simp only [tally,← Finset.mul_sum]
  conv_lhs => rhs; arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,h.fst,mul_comm (A _ _) _,mul_assoc]

theorem tally_center (p : ℝ) (F : Triple V) (j : V) :
    ∑ i ∈ Z, ∑ k ∈ Z, tally p J F ((i,j),(j,k)) =
    4*p^2 * ∑ u, ∑ v, A u j * B' j v * F u j v := by
  simp_rw [tally_next h p F (_,j)]
  simp only [← Finset.mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul,h.fst,Finset.mul_sum]
  simp only [mul_assoc]

end LinearCycles.Tests
end
