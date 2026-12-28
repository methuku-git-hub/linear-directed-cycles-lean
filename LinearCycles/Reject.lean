module

public import LinearCycles.Joint

/-! A sampled endpoint can only use retained steps. In either
direction the opposite endpoint then fails with little mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

open Prune
variable {D τ B : ℝ} {K : Kernel V} {T : Triple V} {E : Digraph V} {o : V}

def reject (T : Triple V) (u j v : V) : ℝ := if T u j v = 0 then 1 else 0

omit [Fintype V] in
theorem reject_pos (T : Triple V) (u j v : V) : 0 ≤ reject T u j v := by
  unfold reject; split <;> norm_num

variable (h : Frame X r K D τ B T E Z)
include h

theorem Frame.reject_id (u j v : V) :
    Q K u j * Q K j v * reject T u j v = Q K u j * Q K j v - T u j v := by
  by_cases he : T u j v = 0
  · simp [reject,he]
  rw [reject,ite_eq_right he,(h.pr.discrete u j v).resolve_left he,mul_zero,sub_self]

theorem Frame.next_failure {e : Arc V} {u : V} (hj : joint T Z o e u ≠ 0) :
    ∑ v, right (share T Z) e.2 v * reject T u e.2 v ≤ 2*B*τ := by
  let j := e.2
  have hq := Q_stochastic h.st
  obtain ⟨ha,hb⟩ := (h.joint_bound hj).2
  have hpos := lt_of_le_of_ne (hq.nonneg _ _) (Ne.symm hb)
  change 0 < Q K u j at hpos
  have hh : (∑ v, Q K j v * reject T u j v) ≤ τ := by
    apply le_of_mul_le_mul_left _ hpos
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc,h.reject_id]
    rw [sum_sub_distrib,← Finset.mul_sum,hq.row,mul_one]
    have he : (1-τ)*Q K u j ≤ ∑ v, T u j v := (h.pr.kept u j ha).1
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) h.hb.le))
  rw [Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.marginal_cap _ _).2 (reject_pos _ _ _ _)

theorem Frame.prev_failure {e : Arc V} {v : V} (hj : joint T Z o e v ≠ 0) :
    ∑ u, left (share T Z) u e.1 * reject T u e.1 v ≤ 2*B*τ := by
  let j := e.1
  have hq := Q_stochastic h.st
  obtain ⟨ha,hb⟩ := (h.joint_bound hj).1
  have hpos := lt_of_le_of_ne (hq.nonneg _ _) (Ne.symm hb)
  change 0 < Q K j v at hpos
  have hh : (∑ u, Q K u j * reject T u j v) ≤ τ := by
    apply le_of_mul_le_mul_left _ hpos
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc,mul_comm (Q K j v) (Q K _ j),h.reject_id]
    rw [sum_sub_distrib,← Finset.sum_mul,hq.col,one_mul]
    have he : (1-τ)*Q K j v ≤ ∑ u, T u j v := (h.pr.kept j v ha).2
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) h.hb.le))
  rw [Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.marginal_cap _ _).1 (reject_pos _ _ _ _)

end LinearCycles.Tests
end
