module

public import LinearCycles.OscTail

/-! A finite variance bound for the hard multipliers. Revealing each coordinate adds at most its expected change times twice the largest change. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

variable {X : Type} [Fintype X] (P : Law X)

theorem centered_square (G : X → ℝ) (u : ℝ) :
    P.mean (fun x => (G x - u)^2) = P.mean (fun x => (G x)^2) - 2 * P.mean G * u + u^2 := by
  simp only [sub_sq,Law.plus,Law.minus,Law.scale_right,Law.scale,Law.mean_const]

theorem best_center (G : X → ℝ) (u : ℝ) :
    P.mean (fun x => (G x - P.mean G)^2) ≤ P.mean (fun x => (G x-u)^2) := by
  rw [centered_square,centered_square]
  linarith only [sq_nonneg (u-P.mean G)]

theorem split_variance (G H : X → ℝ) :
    P.mean (fun x => (G x - P.mean G)^2) ≤ 2 * P.mean (fun x => (H x - P.mean H)^2) +
      2 * P.mean (fun x => (G x - H x)^2) := by
  refine (best_center P G (P.mean H)).trans ?_
  rw [← Law.scale,← Law.scale,← Law.plus]
  exact P.mono fun x => by linarith only [sq_nonneg ((H x-P.mean H)-(G x-H x))]

variable (Λ : ∀ i, Law (Ω i)) {G : (∀ i, Ω i) → ℝ} {C : ∀ i, Ω i → ℝ}

theorem reveal_square (ho : Oscillates G C) (hb : ∀ i a, C i a ≤ b)
    (J : Finset I) (x : ∀ i, Ω i) :
    (reveal Λ Jᶜ x).mean (fun y => (G y)^2) ≤
      ((reveal Λ Jᶜ x).mean G)^2 + 2*b * ∑ i ∈ J, (Λ i).mean (C i) := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp [reveal_all]
  | @insert j J hj ih =>
    have hn : j ∉ (insert j J)ᶜ := by simp
    have he : insert j (insert j J)ᶜ = Jᶜ := by
      ext i; by_cases e : i = j <;> simp [e,hj]
    have hd := coupled_oscillation Λ ho (insert j J)ᶜ x j
    rw [← tower Λ _ x j hn,← tower Λ _ x j hn G,he,sum_insert hj]
    rw [he] at hd
    refine ((Λ j).mono fun a => ih (Function.update x j a)).trans ?_
    have hh := (Λ j).oscillation_variance _ (C j) (hb j) hd
    rw [centered_square] at hh
    rw [Law.plus,Law.mean_const]
    linarith only [hh]

theorem independent_variance (ho : Oscillates G C) (hb : ∀ i a, C i a ≤ b) :
    (independent Λ).mean (fun x => (G x - (independent Λ).mean G)^2) ≤
      2*b * ∑ i, (Λ i).mean (C i) := by
  have hn : Nonempty (∀ i, Ω i) := by
    by_contra! h
    have hh := (independent Λ).norm
    simp at hh
  have hu := reveal_square Λ ho hb univ hn.some
  rw [compl_univ,reveal_empty] at hu
  rw [centered_square]
  linarith only [hu]

end LinearCycles.ListChoice
end
