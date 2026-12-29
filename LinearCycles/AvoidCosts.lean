module

public import LinearCycles.LocalFamily

/-! A product estimate for adding tests one at a time. It will also apply when the first tests were chosen to be independent of a specified observation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}
namespace Family
variable (F : Family V Ω)


def safe (J : Finset F.Id) (x : ∀ i, Ω i) := ∀ i ∈ J, ¬ F.bad i x
def success (J : Finset F.Id) := (independent P).prob (F.safe J)

theorem avoid_difference (J : Finset F.Id) (i : F.Id) :
    F.success P J - F.success P (insert i J) =
      (independent P).mean (fun x => if F.safe J x then flag (F.bad i) x else 0) := by
  have ht := avoid_diff P F.bad i J
  simp only [success,prob_sum]
  refine ht.trans (Law.congr _ fun x _ => ?_)
  change flag _ _ * flag (F.safe J) x = _
  simp only [flag,mul_ite,mul_one,mul_zero]

theorem chain (J : Finset F.Id) (g : F.Id → ℝ) (hg : ∀ i, 0 ≤ g i) (hs : ∀ i, g i ≤ 1/2)
    (hp : ∀ K ⊂ J, ∀ i ∈ J, i ∉ K →
      (1 - g i) * F.success P K ≤ F.success P (insert i K))
    {T : Finset F.Id} (hT : T ⊆ J) :
    F.success P T ≤ exp (2*∑ i ∈ J \ T, g i) * F.success P J := by
  suffices h : ∀ U : Finset F.Id, U ⊆ J \ T →
      exp (-(2*∑ i ∈ U, g i)) * F.success P T ≤ F.success P (U ∪ T) by
    have hb := h _ (Subset.rfl : J \ T ⊆ J \ T)
    rw [sdiff_union_of_subset hT,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hb
    exact hb
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    intro hu
    obtain ⟨hj,hv⟩ := mem_sdiff.mp (hu (mem_insert_self _ _))
    have hm : U ⊆ J \ T := (subset_insert _ _).trans hu
    have ht : i ∉ U ∪ T := by simp [hi,hv]
    have he : U ∪ T ⊂ J := Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset (hm.trans sdiff_subset) hT,fun eq => ht (eq.symm ▸ hj)⟩
    rw [sum_insert hi,mul_add,neg_add,exp_add,mul_assoc,insert_union]
    exact (mul_le_mul (charge_bound (hs i) (hg i)) (ih hm)
      (mul_nonneg (exp_pos _).le ((independent P).prob_range _).1)
      (by linarith [hs i])).trans (hp _ he i hj ht)

end Family

end LinearCycles.Law
end
