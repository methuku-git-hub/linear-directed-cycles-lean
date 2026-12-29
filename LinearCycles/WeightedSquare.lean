module

public import LinearCycles.ScoreExpectation

/-! Two finite second moment estimates. Averaging errors needs no independence. For family activations the small individual weights improve the diagonal term. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

theorem weighted_square_bound {J : Type} {E : Finset J} {w : J → ℝ}
    (hw : ∀ i ∈ E, 0 ≤ w i) (ht : ∑ i ∈ E, w i ≤ 1) (g : J → ℝ) :
    (∑ i ∈ E, w i * g i)^2 ≤ ∑ i ∈ E, w i * (g i)^2 := by
  let z := ∑ i ∈ E, w i * g i
  have he : 0 ≤ ∑ i ∈ E, (w i * (g i)^2 - w i * g i * (2*z) + w i * z^2) := by
    refine sum_nonneg fun i hi => ?_
    linarith only [mul_nonneg (hw i hi) (sq_nonneg (g i - z))]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul] at he
  change 0 ≤ (∑ i ∈ E, w i * (g i)^2) - z * (2*z) + (∑ i ∈ E, w i)*z^2 at he
  change z^2 ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right ht (sq_nonneg z)]

theorem weighted_second {J O : Type} [Fintype O] {E : Finset J} {w : J → ℝ}
    (P : Law O) (hw : ∀ i ∈ E, 0 ≤ w i) (ht : ∑ i ∈ E, w i ≤ 1)
    (g : J → O → ℝ) (hu : 0 ≤ b) (hg : ∀ i ∈ E, P.mean (fun x => g i x ^ 2) ≤ b) :
    P.mean (fun x => (∑ i ∈ E, w i * g i x)^2) ≤ b := by
  refine (P.mono fun x => weighted_square_bound hw ht (fun i => g i x)).trans ?_
  rw [Law.sum]
  refine le_trans ?_ (mul_le_of_le_one_left hu ht)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [Law.scale]
  exact mul_le_mul_of_nonneg_left (hg _ hi) (hw _ hi)

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v z : V} {N : ℕ}
    {s : State I V Ω} {T : I → V → ℝ} {p : ℝ} {Λ : ∀ i, Law (Option (Ω i))}
    {x : Proposals Ω} {B C : V → ℝ} {θ u : ℝ} {q : Item Ω}
    {P : Law (Proposals Ω)}
variable {w : I → ℝ}

theorem Trial.weighted_bits (ha : D.Trial s p) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i ≤ 1) (hu : ∀ i, w i ≤ u) (hne : 0 ≤ u) :
    (independent ha.law).mean (fun x => (∑ i, w i * onBit (x i))^2) ≤ p*u + p^2 := by
  let f := fun (i : I) (a : Option (Ω i)) => w i * onBit a
  have hf (i a) : 0 ≤ f i a := mul_nonneg (hw i) (bit_range _).1
  have hm : ∑ i, (ha.law i).mean (f i) ≤ p := by
    refine le_trans ?_ (mul_le_of_le_one_left ha.pos.le ht)
    rw [Finset.sum_mul]
    exact sum_le_sum fun i _ => (Law.scale _ (w i) onBit).le.trans
      (mul_le_mul_of_nonneg_left (ha.bit_le i) (hw i))
  simp only [sq]
  refine (cross_sum ha.law hf hf).trans (add_le_add ?_ (mul_le_mul hm hm
    (sum_nonneg fun i _ => (ha.law i).ge_zero (hf i)) ha.pos.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hne)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← Law.scale_right]
  exact (ha.law i).mono fun a => mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (hw i) (bit_range a).2).trans (hu i)) (hf _ _)

end Lists

end LinearCycles.ListChoice
end
