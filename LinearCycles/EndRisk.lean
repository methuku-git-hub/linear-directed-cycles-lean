module

public import LinearCycles.EndJump
public import LinearCycles.EndPayment
public import LinearCycles.GuardStage

/-! The end tests use a larger tolerance than the tests on one family. With the per-site upper bound twice the bulk threshold their jump allowance suffices for the same exponential tail. -/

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
variable {S₀ : T → Finset V}
namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Ready F₀ W)

def endError (r N D₂ : ℕ) (ρ : ℝ) :=
  26*((windowSize r N:ℝ)*ρ) + cutoff N (D₂/10)

def endAllowance (N D₂ : ℕ) := 4*(N:ℝ)*(2*cutoff N D₂)

def losses (s : Stage E p J n F₀ D₂) (h : Ready F₀ W) (S : T → Finset V) :=
  (familyTests E s.scale s.site h.charge F₀ h.active W).endTerms S

def badEnd (s : Stage E p J n F₀ D₂) (h : Ready F₀ W) (S : T → Finset V)
    (A : Finset (Place p × V)) :=
  (s.losses h S).failure A J n ((N:ℝ)^110) (endAllowance N D₂) (cutoff N (D₂/10))

include s
theorem end_jump_price (hd : 400 ≤ D₂) :
    endAllowance N D₂ ≤ cutoff N (D₂-2)/2 := by
  have hp := s.scale.pos
  have hn : (200:ℝ) ≤ N := by exact_mod_cast s.scale.large
  unfold endAllowance cutoff
  rw [show D₂ = 2+(D₂-2) by omega,pow_add,show 2+(D₂-2)-2 = D₂-2 by omega]
  field_simp
  linarith only [hn]

theorem error_small : endError p.radius N D₂ ρ ≤ 13 := by
  have hh := (exp_le_exp.mp (s.scale.fee s.site))
  have hl : cutoff N (D₂/10) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.one)
  rw [endError]
  linarith only [hh,hl]

variable (hd : δ ≤ 1/10) (hs : ∀ o, (S₀ o).card ≤ windowSize p.radius N)
include hd hs h

theorem end_start (A : Finset (Place p × V)) (x : ∀ i, Ω i) :
    ((s.losses h S₀).tests A).total J 0 x + cutoff N (D₂/10) ≤ endError p.radius N D₂ ρ := by
  have hh := (familyTests E s.scale s.site h.charge F₀ h.active W).end_initial S₀ hd hs A J x
  refine add_le_add (hh.trans ?_) le_rfl
  have hp := E.positive
  exact (mul_le_mul_of_nonneg_right (h.value A) (by positivity :
    0 ≤ 2*((windowSize p.radius N:ℝ)*ρ))).trans_eq (by ring)

theorem end_risk (hl : 400 ≤ D₂) (A : Finset (Place p × V)) :
    (independent P).prob (s.badEnd h S₀ A) ≤ exp (-((N:ℝ)^20)) := by
  refine (s.losses h S₀).risk s.injective s.scale.large (s.site.trans s.scale.rate)
    h.count (fun z => by simp [losses,Collection.endTerms]) ?_
    (by omega : 2*(D₂/10)+241 ≤ D₂-2) (by have := s.size; omega) (s.end_jump_price hl)
  intro x
  have he := (s.end_start h hd hs A x).trans s.error_small
  linarith only [he,s.slack,show 0 ≤ cutoff N (D₂/10) by unfold cutoff; positivity,
    show 0 ≤ cutoff N (3*D₂) by unfold cutoff; positivity]

end Stage

end LinearCycles.Guards
end
