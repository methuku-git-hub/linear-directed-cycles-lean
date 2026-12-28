module

public import LinearCycles.Comparison
public import LinearCycles.OscTail

/-! The distant contribution to a comparison test, before excluding any
allocation outcomes. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open Finset
variable {Ω : Type} [Fintype Ω] (p : Law Ω) {ι : Type} [Fintype ι]

theorem center_square (f : Ω → ℝ) :
    p.mean (fun x => (p.center f x)^2) = p.mean (fun x => (f x)^2) - (p.mean f)^2 := by
  simp only [center,sub_sq,plus,minus,scale,scale_right,mean_const]; ring

theorem centered_sum_sq (f : ι → Ω → ℝ)
    (he : ∀ i j, i ≠ j → p.mean (fun x => f i x * f j x) = p.mean (f i) * p.mean (f j)) :
    p.mean (fun x => (∑ i, p.center (f i) x)^2) =
      ∑ i, (p.mean (fun x => (f i x)^2) - (p.mean (f i))^2) := by
  have hd (i j : ι) (h : i ≠ j) :
      p.mean (fun x => p.center (f i) x * p.center (f j) x) = 0 := by
    simp only [center,sub_mul,mul_sub,minus,mean_const,scale,scale_right,he i j h]; ring
  classical
  simp only [sq,Finset.sum_mul,Finset.mul_sum,Law.sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ h => hd j i h)]
  simpa only [sq] using p.center_square (f i)

theorem center_abs (f : Ω → ℝ) (a : ℝ) :
    p.mean (fun x => |p.center f x|) ≤ 2 * p.mean (fun x => |f x - a|) := by
  have h (x : Ω) : |p.center f x| ≤ |f x - a| + |p.mean f - a| := by
    unfold center
    simpa only [abs_sub_comm a (p.mean f)] using abs_sub_le (f x) a (p.mean f)
  have hh := p.mono h
  rw [plus,mean_const] at hh
  have he : |p.mean f - a| ≤ p.mean fun x => |f x - a| := by
    have he' : |p.mean (fun x => f x - a)| ≤ p.mean fun x => |f x - a| := by
      rw [abs_le]
      constructor
      · have h₀ := p.mono fun x => neg_le_abs (f x - a)
        simp only [mean,mul_neg,sum_neg_distrib] at h₀ ⊢
        linarith
      exact p.mono fun x => le_abs_self _
    rwa [minus,mean_const] at he'
  linarith

end LinearCycles.Law

namespace LinearCycles.Comparison
open Finset Law

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (V : ∀ i, Ω i → ℝ)

def lift (i : ι) (x : ∀ i, Ω i) := V i (x i)

theorem distant :
    let p := independent P
    p.mean (noise p (lift V)) = 0 ∧
      p.mean (fun x => (noise p (lift V) x)^2) ≤ ∑ i, (P i).mean (fun a => (V i a)^2) := by
  let p := independent P
  have hd (i : ι) : Depends {i} (lift V i) := by
    intro y z he; exact congrArg (V i) (he i (mem_singleton_self i))
  have hi (i j : ι) (h : i ≠ j) :
      p.mean (fun x => lift V i x * lift V j x) = p.mean (lift V i) * p.mean (lift V j) :=
    independent_mul P _ (hd i) (hd j) (by simpa using h)
  constructor
  · unfold noise
    simp [Law.sum,Law.center_mean]
  unfold noise
  rw [Law.centered_sum_sq _ _ hi]
  refine sum_le_sum ?_
  intro i _
  exact (sub_le_self _ (sq_nonneg _)).trans_eq (coordinate_mean P i (fun a => (V i a)^2))

end LinearCycles.Comparison
end
