module

public import LinearCycles.EndRisk

/-! Joint control of all marked end tests gives the total lost weight. The individual bounds through bulk sites are needed only up to the previous disclosure. -/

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

def endControl (E : Experiment P V ρ δ N) (J : ℕ → ι) (n F₀ D₂ : ℕ)
    (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀) (S : T → Finset V) (x : ∀ i, Ω i) :=
  ∀ j < n, ∀ (A : Finset (Place p × V)) (v : V),
    (∑ o, if v ∈ S o then markFactor N F₀ ^ A.card * (W o).adjusted E (past J j) x A else 0) ≤
      2 * cutoff N D₂

variable (hd : δ ≤ 1/10) (hs : ∀ o, (S₀ o).card ≤ windowSize p.radius N)
    (hc : endControl E J n F₀ D₂ W S₀ x) (hx : ∀ A, ¬ s.badEnd h S₀ A x)
include s h hd hs hc hx

theorem end_stable (hj : j ≤ n) : (s.losses h S₀).stable J j x (cutoff N (D₂/10)) := by
  refine (s.losses h S₀).all_steps (U := (N:ℝ)^110) (b := endAllowance N D₂)
    (by unfold cutoff; positivity) (fun A => ?_) ?_ hx j hj
  · exact ((s.end_start h hd hs A x).trans s.error_small).trans
      ((le_add_of_nonneg_right (by unfold cutoff; positivity)).trans s.slack)
  intro k hk _ A a _
  exact (familyTests E s.scale s.site h.charge F₀ h.active W).end_jump S₀
    (fresh J s.injective k hk) (by unfold cutoff; positivity) (hc k hk A) a

theorem end_loss :
    ∑ o, (1-E.survival (S₀ o) x) * (W o).adjusted E univ x ∅ ≤ endError p.radius N D₂ ρ := by
  have he := (le_abs_self _).trans (s.end_stable h hd hs hc hx le_rfl ∅)
  refine ((familyTests E s.scale s.site h.charge F₀ h.active W).payment S₀ s.full x).trans ?_
  change ((s.losses h S₀).tests ∅).total J n x ≤ _
  linarith only [he,s.end_start h hd hs ∅ x]

end Stage

end LinearCycles.Guards
end
