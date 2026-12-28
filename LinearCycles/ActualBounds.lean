module

public import LinearCycles.ActualPair
public import LinearCycles.LastScale
public import LinearCycles.CoreActual

/-! The per-family inequalities of the tour proposition given success in both experiments, before choosing simultaneous outcomes. -/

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
variable [Fintype V]
namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (h : Starts F₀ (actualStart F N D₂)) (hx : s.Success h.ready x)
variable (hx' : s'.Success (s.actual_ready h hx) x')
include hx hx'

theorem final_total (hd : δ ≤ 1/10) (hd' : δ' ≤ 1/10) (hl : 400 ≤ D₂)
    (hp : F.Prepared (p.radius+3) D₂ N) (hs : LastScale p.radius N) :
    999/1000 ≤ ∑ o, s.finalMass s' F x x' o ∧ ∑ o, s.finalMass s' F x x' o ≤ 1001/1000 := by
  have he := hs.negligible (by omega : 1 ≤ 3*D₂)
  constructor
  · linarith only [s.final_lower s' h hx hx' hd hd' (by omega) hp,
      hs.end_bound hl s.site,hs.end_bound hl s'.site,hs.negligible (by omega : 1 ≤ 2*D₂-3),he]
  linarith only [he,s.final_one s' h hx hx']

theorem final_middle (hl : 1 ≤ D₂) {v : V} (hv : v ∈ F.middle N D₂) :
    (∑ o, if visits F v o then s.finalMass s' F x x' o else 0) ≤ 2*F.site v := by
  simpa only [max_eq_left (F.mem_middle.mp hv).1] using s.final_sites s' h hx hx' hl v

theorem final_bulk (hl : 1 ≤ D₂) {v : V} (hv : F.bulk N D₂ v) :
    (∑ o, if visits F v o then s.finalMass s' F x x' o else 0) ≤ 2*cutoff N D₂ := by
  simpa only [max_eq_right (le_of_lt (show F.site v < _ from hv))] using
    s.final_sites s' h hx hx' hl v

omit hx hx' in
theorem final_deep (hh : 0 < s.finalMass s' F x x' o) {a : Place p} (ha : a ∈ F.deep) :
    F.bulk N D₂ (F.visit o a) :=
  F.start_deep (s.final_avoids s' hh).1 ha

end Stage

end LinearCycles.Guards
end
