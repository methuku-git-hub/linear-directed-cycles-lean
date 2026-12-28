module

public import LinearCycles.StrongInitial
public import LinearCycles.PriceMultiplier

/-! Every marked subtotal for one family through a strong root is small throughout the two experiments, including immediately before a disclosure involving its configuration. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}
variable {w : T → ℝ}
variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type} [∀ i, Fintype (Ω' i)]
  {P' : ∀ i, Law (Ω' i)} {ρ' δ' : ℝ} {E' : Experiment P' V ρ' δ' N}
  {J' : ℕ → ι'} {n' : ℕ} {x' : ∀ i, Ω' i} {u' : T → ℝ}

variable {d J₀ : ℕ}

structure StrongStart (F₀ d : ℕ) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1) : Prop
    extends Starts F₀ W where
  small : scaled F₀ W ∅ ≤ 13*cutoff N (d/2)

namespace Stage
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (he : Exponents J₀ d D₂ F₀)
    (h : StrongStart F₀ d W) (hx : s.passed h.toStarts.ready x)

include s he h
theorem small_start (A : Finset (Place p × V)) :
    scaled F₀ W A ≤ 13*cutoff N (d/2) := by
  rcases A.eq_empty_or_nonempty with rfl|hh
  · exact h.small
  exact (h.extra A (card_pos.mpr hh)).trans (he.extra s.one)

include hx
theorem first_strong (hj : j ≤ n) (A : Finset (Place p × V)) :
    current E J j F₀ W x A ≤ strongCost N d := by
  have hp : 0 ≤ cutoff N (3*D₂) := by unfold cutoff; positivity
  linarith only [hp,s.small_start he h A,he.price s.one,s.upper _ hx hj A]

theorem second_strong (hx' : s'.passed (s.after_ready h.toStarts hx) x')
    (hj : j ≤ n') (A : Finset (Place p × V)) :
    current E' J' j F₀ (s.after W x) x' A ≤ strongCost N d := by
  exact (s.second s' h.toStarts hx (retain_nn E F D₂ x) (retain_le _ _ _ _) hx' hj A).trans
    ((add_le_add (s.small_start he h A) le_rfl).trans (he.price s.one))

end Stage

end LinearCycles.Guards
end
