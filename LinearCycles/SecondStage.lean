module

public import LinearCycles.GuardPass

/-! The experiments may have unrelated coordinate spaces. The final weights preserve upper bounds up to the sum of the two errors. For the lower bound keep both deletion losses explicit. -/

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
namespace Stage
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (h : Starts F₀ W) (hx : s.passed h.ready x)
    (hu : ∀ o, 0 ≤ u o) (hu' : ∀ o, u o ≤ 1)
    (hx' : s'.passed (s.next_ready h hx hu hu') x')
include hx hx'

theorem second (hj : j ≤ n') (A : Finset (Place p × V)) :
    current E' J' j F₀ (s.deliver W x hu) x' A ≤ scaled F₀ W A + 2*cutoff N (3*D₂) := by
  have he := s'.upper (s.next_ready h hx hu hu') hx' hj A
  have hf := (s.delivery_le W x hu hu' A).trans (s.upper h.ready hx le_rfl A)
  linarith only [he,hf]

theorem second_positive (hj : j ≤ n') (ha : 1 ≤ B₀.card) (hd : 1 ≤ D₂) :
    current E' J' j F₀ (s.deliver W x hu) x' B₀ ≤ cutoff N (2*D₂) := by
  have hs := s.size
  have hp := s.scale.pos
  have hh : cutoff N (10*F₀) ≤ cutoff N (3*D₂) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ s.one (by omega))
  have he : 3*cutoff N (3*D₂) ≤ cutoff N (2*D₂) := by
    have hN : (200:ℝ) ≤ N := by exact_mod_cast s.scale.large
    have hu := (by linarith : (3:ℝ) ≤ N).trans (le_self_pow₀ s.one (by omega : D₂ ≠ 0))
    rw [cutoff,cutoff,show 3*D₂ = D₂+2*D₂ by omega,pow_add]
    field_simp
    exact hu
  exact (s.second s' h hx hu hu' hx' hj B₀).trans (by linarith only [he,hh,h.extra B₀ ha])

theorem final_le (hv : ∀ o, 0 ≤ u' o) (hv' : ∀ o, u' o ≤ 1) (A : Finset (Place p × V)) :
    scaled F₀ (s'.deliver (s.deliver W x hu) x' hv) A ≤ scaled F₀ W A + 2*cutoff N (3*D₂) :=
  (s'.delivery_le _ x' hv hv' A).trans (s.second s' h hx hu hu' hx' le_rfl A)

theorem final_ge (hv : ∀ o, 0 ≤ u' o) :
    scaled F₀ W ∅ - 2*cutoff N (3*D₂) ≤ scaled F₀ (s'.deliver (s.deliver W x hu) x' hv) ∅ +
      (∑ o, (1-u o) * (W o).adjusted E univ x ∅) +
      ∑ o, (1-u' o) * (s.deliver W x hu o).adjusted E' univ x' ∅ := by
  linarith only [s.loss_identity h.ready hx hu,s'.loss_identity (s.next_ready h hx hu hu') hx' hv]

end Stage

end LinearCycles.Guards
end
