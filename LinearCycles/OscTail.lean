module

public import LinearCycles.Oscillation

/-! A one-sided exponential tail for a function of independent coordinates
with bounded oscillation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))
open Real
variable {f : (∀ i, Ω i) → ℝ} {c : ∀ i, Ω i → ℝ} {b θ : ℝ}

theorem osc_mgf (ho : Oscillates f c) (hb : ∀ i a, c i a ≤ b)
    (ht : 0 ≤ θ) (ht' : θ*(2*b) ≤ 1) (r : Finset ι) (x : ∀ i, Ω i) :
    (reveal P rᶜ x).mean (fun y => exp (θ*f y)) ≤
      exp (θ*(reveal P rᶜ x).mean f + θ^2*(2*b*∑ i ∈ r, (P i).mean (c i))) := by
  induction r using Finset.induction_on generalizing x with
  | empty => simp [reveal_all]
  | @insert j r hj ih =>
    have hn : j ∉ (insert j r)ᶜ := by simp
    have he : insert j (insert j r)ᶜ = rᶜ := by
      ext i; by_cases e : i = j <;> simp [e,hj]
    have hd := coupled_oscillation P ho (insert j r)ᶜ x j
    rw [← tower P _ x j hn,← tower P _ x j hn f,he,sum_insert hj]
    rw [he] at hd
    refine ((P j).mono fun a => ih (Function.update x j a)).trans ?_
    refine ((P j).osc_exponential _ (c j) (hb j) hd ht ht' _).trans_eq ?_
    exact congrArg exp (by ring)

theorem osc_chernoff (ho : Oscillates f c) (hb : ∀ i a, c i a ≤ b)
    (ht : 0 ≤ θ) (ht' : θ*(2*b) ≤ 1) (t : ℝ) :
    (independent P).prob (fun y => (independent P).mean f + t ≤ f y) ≤
      exp (θ^2*(2*b*∑ i, (P i).mean (c i)) - θ*t) := by
  let p := independent P
  have hn : Nonempty (∀ i, Ω i) := by
    by_contra! h
    have hh := p.norm
    simp at hh
  have hu := osc_mgf P ho hb ht ht' univ hn.some
  rw [compl_univ,reveal_empty] at hu
  have aux : p.prob (fun y => p.mean f + t ≤ f y) * exp (θ*(p.mean f + t)) ≤
      p.mean (fun y => exp (θ * f y)) := by
    rw [prob,← scale_right]
    apply Law.mono
    intro y
    split
    next h => rw [one_mul]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
    rw [zero_mul]; exact (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos (θ*(p.mean f + t)))
  rw [← exp_add]
  exact (aux.trans hu).trans_eq (congrArg exp (by unfold p; ring))

/-- An explicit Bernstein-type upper tail, using a slightly looser absolute
constant than the series expansion in the paper. -/
theorem osc_tail (ho : Oscillates f c) (hb : ∀ i a, c i a ≤ b) (hb' : 0 < b)
    {V t : ℝ} (hv : 2*b*∑ i, (P i).mean (c i) ≤ V) (hv' : 0 ≤ V) (ht : 0 < t) :
    (independent P).prob (fun y => (independent P).mean f + t ≤ f y) ≤
      exp (-(t^2 / (4*(V+b*t)))) := by
  have hp : 0 < V+b*t := by positivity
  let θ := t / (2*(V+b*t))
  have ht₀ : 0 < θ := by unfold θ; positivity
  have ht₁ : θ * (2*b) ≤ 1 := by
    unfold θ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  refine (osc_chernoff P ho hb ht₀.le ht₁ t).trans (exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left (hv.trans (show V ≤ V+b*t by
    linarith [mul_pos hb' ht])) (sq_nonneg θ)
  refine (sub_le_sub_right hh _).trans_eq ?_
  unfold θ
  field_simp
  ring

end LinearCycles.Law
end
