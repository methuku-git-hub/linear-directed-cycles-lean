module

public import LinearCycles.TestEffects
public import LinearCycles.Feedback

/-! The sum of squared positive parts, truncated at one, has coordinate slopes bounded by two. Transfer the statistic bounds through this truncation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset V} {o : Option (Ω j)} {W : Item Ω → ℝ}
variable {B₁ : ℕ}


theorem cap_squares {α : Type} (s : Finset α) (f : α → ℝ) :
    min 1 (∑ a ∈ s, (max (f a) 0)^2) = clip (∑ a ∈ s, (clip (f a))^2) := by
  have hn : 0 ≤ ∑ a ∈ s, (clip (f a))^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [show clip (∑ a ∈ s, (clip (f a))^2) = min 1 (∑ a ∈ s, (clip (f a))^2) by
    rw [clip,max_eq_right hn]]
  by_cases hh : ∀ a ∈ s, f a ≤ 1
  · exact congrArg (min 1) (sum_congr rfl fun a ha => by
      rw [clip,max_comm, min_eq_right (max_le zero_le_one (hh a ha))])
  push Not at hh
  obtain ⟨a,ha,hu⟩ := hh
  have he : clip (f a) = 1 := min_eq_left (hu.le.trans (le_max_right _ _))
  rw [min_eq_left (show 1 ≤ ∑ a ∈ s, (max (f a) 0)^2 from
    le_trans (one_le_pow₀ (hu.le.trans (le_max_left _ _)))
      (single_le_sum (f := fun a => (max (f a) 0)^2) (fun _ _ => sq_nonneg _) ha)),
    min_eq_left (show 1 ≤ ∑ a ∈ s, (clip (f a))^2 from le_trans (by simp [he])
      (single_le_sum (f := fun a => (clip (f a))^2) (fun _ _ => sq_nonneg _) ha))]

theorem cap_shift {α : Type} (s : Finset α) (f g : α → ℝ) :
    |min 1 (∑ a ∈ s, (max (f a) 0)^2) - min 1 (∑ a ∈ s, (max (g a) 0)^2)| ≤
      ∑ a ∈ s, 2 * |f a - g a| := by
  rw [cap_squares,cap_squares]
  refine (clip_lipschitz _ _).trans ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (clip_mem _).1 (clip_mem _).1)]
  exact mul_le_mul (by linarith only [(clip_mem (f a)).2,(clip_mem (g a)).2])
    (clip_lipschitz _ _) (abs_nonneg _) zero_le_two

namespace Ready
variable (hr : F.Ready)
include hr

theorem x_jump (ha : F.S.valid a) :
    FromRest (F.X a) (fun j o => 8 * F.hCost a j o) :=
  statistic_jump hr.round.geo.order hr.round.pins hr.round.charge.pos hr.round.board ha
    hr.round.clock (fun q _ => hr.round.toPrepared.keep_floor a q)

theorem clipped_jump (q : Item Ω) :
    FromRest (F.clipped q) (fun j o => 16 * F.testCost q j o) := by
  intro j x o
  dsimp only [clipped,testCost]
  refine (cap_shift _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [add_sub_add_left_eq_sub]
  linarith only [hr.x_jump (mem_tests.mp ha).1 j x o]

end Ready
end RoundData

end LinearCycles.ListChoice
end
