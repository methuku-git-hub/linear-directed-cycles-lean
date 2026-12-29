module

public import LinearCycles.OmittedTerms
public import LinearCycles.LengthLoss

/-! Summing the energy lower bound costs at most one. Nested omissions provide a simultaneous comparison on every common list. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem inverse_steps (S : Scheme V) (a : V × V) :
    ∑ h ∈ S.steps a, ((h:ℝ)^2)⁻¹ ≤ 1 := by
  rw [← sum_attach (S.steps a) (fun h => ((h:ℝ)^2)⁻¹)]
  have hu := Kernel.length_loss
    (len := fun i : ↥(S.steps a) => i.val)
    (w := fun i : ↥(S.steps a) => ((i.val:ℝ)^2)⁻¹)
    Subtype.val_injective (m := 1) le_rfl
    (fun i => level_pos (mem_filter.mp i.property).1)
    (fun i => by simp)
  simpa using hu

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem energy_lower (S : Scheme V) (Z : V × V → ℕ → ℝ) (a : V × V) :
    2*(∑ h ∈ S.steps a, Z a h) - 1 ≤ S.energy Z a := by
  refine le_trans (sub_le_sub le_rfl (S.inverse_steps a)) ?_
  rw [Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun h hh => Feedback.linear_lower ?_ _
  have hp : 0 < h := by
    have := level_pos (mem_filter.mp hh).1
    omega
  positivity

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem own (Z : V × V → ℕ → ℝ) (ha : S.member D a q) :
    S.energy Z a ≤ S.omitted D Z a q := by
  have hn (b) (_ : b ∈ S.tests D q) : 0 ≤ ∑ h ∈ S.omittedSet a b, contribution Z b h :=
    sum_nonneg fun _ hh => contribution_nn Z (mem_filter.mp hh).1
  refine le_trans ?_ (single_le_sum hn (mem_tests.mpr ha))
  rw [self_set ha.1,energy]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem gain (Z : V × V → ℕ → ℝ) (hb : S.member D b q)
    (he : a.1 = b.1) (hg : (S.radius a:ℝ) < S.gap b) :
    S.omitted D Z a q + S.energy Z b ≤ S.omitted D Z b q := by
  have hr : S.radius a ≤ S.radius b := by
    refine Nat.cast_le (α := ℝ) |>.mp ?_
    linarith only [hg,(radius_bounds hb.1).2,show 0 ≤ S.gap b from S.metric.nn _ _]
  have hm := mem_tests.mpr hb
  unfold omitted
  rw [← add_sum_erase _ (fun e => ∑ h ∈ S.omittedSet a e, contribution Z e h) hm,
      ← add_sum_erase _ (fun e => ∑ h ∈ S.omittedSet b e, contribution Z e h) hm,
      distant_set he hg,self_set hb.1,sum_empty,zero_add,add_comm]
  refine add_le_add le_rfl (sum_le_sum fun e _ => ?_)
  exact sum_le_sum_of_subset_of_nonneg (nested he hr e)
    fun _ hh _ => contribution_nn Z (mem_filter.mp hh).1

end Scheme

end LinearCycles.ListChoice
end
