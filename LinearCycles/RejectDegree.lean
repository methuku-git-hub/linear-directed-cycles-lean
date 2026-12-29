module

public import LinearCycles.RejectIncidence

/-! Bound the probability of a non-loop edge by conditioning on one proposal and summing the chances of a common label. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Rejection
variable (P : ∀ i, Law (Ω i)) (F : ∀ i, Ω i → Prop) (B : ∀ i, Ω i → Finset V)

def labelLoad (v : V) := ∑ i, (P i).prob fun a => v ∈ B i a

omit [Fintype I] [DecidableEq I] in
theorem overlap (i j : I) (a : Ω i) :
    (P j).prob (fun q => ¬Disjoint (B i a) (B j q)) ≤
      ∑ v ∈ B i a, (P j).prob (fun q => v ∈ B j q) := by
  unfold Law.prob
  rw [← Law.sum]
  refine Law.mono _ fun q => ?_
  have hn (v : V) (_ : v ∈ B i a) : 0 ≤
      @ite ℝ (v ∈ B j q) (Classical.propDecidable _) 1 0 := by split <;> norm_num
  split
  next h =>
    obtain ⟨v,hv,hq⟩ := not_disjoint_iff.mp h
    exact (ite_eq_left hq).symm.trans_le (single_le_sum hn hv)
  exact sum_nonneg hn

theorem degree (i : I) :
    ∑ j ∈ univ.erase i, (independent P).prob (edge F B (i,j)) ≤
      (P i).mean (fun a => ∑ v ∈ B i a, labelLoad P B v) := by
  let g := fun j a => (P j).prob (fun q => ¬Disjoint (B i a) (B j q))
  have h (j : I) (hj : j ∈ univ.erase i) :
      (independent P).prob (edge F B (i,j)) = (P i).mean (g j) := by
    have hn := Ne.symm (mem_erase.mp hj).1
    have he : edge F B (i,j) = fun x => ¬Disjoint (B i (x i)) (B j (x j)) := by
      ext x; simp [edge,hn]
    rw [he]
    exact pair_mean P i j hn (fun a q => Law.flag (fun t => ¬Disjoint (B i a) (B j t)) q)
  rw [sum_congr rfl h,← Law.sum]
  refine Law.mono _ fun a => ?_
  have hh : ∑ j ∈ univ.erase i, g j a ≤ ∑ j, g j a :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => ((P j).prob_range _).1
  exact hh.trans ((sum_le_sum fun j _ => overlap P B i j a).trans_eq sum_comm)

theorem incident (i : I) (hμ : 0 ≤ μ) (ht : ∀ v, labelLoad P B v ≤ μ)
    (hb : (P i).mean (fun a => ((B i a).card : ℝ)) ≤ b) :
    incidence P (edge F B) i ≤ (P i).prob (F i) + 2 * (b * μ) := by
  rw [count]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((degree P F B i).trans ?_) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hμ)
  rw [← Law.scale_right]
  refine Law.mono _ fun a => ?_
  exact (sum_le_sum fun v (_ : v ∈ B i a) => ht v).trans_eq (by simp)

end Rejection

end LinearCycles.ListChoice
end
