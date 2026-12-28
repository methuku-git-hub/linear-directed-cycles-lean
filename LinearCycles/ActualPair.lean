module

public import LinearCycles.AfterAvoids

/-! Two independent reservation experiments on one family. Record the mass of the actual weights, without normalization, and the pointwise estimate on all visits. -/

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

theorem actual_ready : s.Success h.ready x → Ready F₀ (s.after (actualStart F N D₂) x) :=
  fun hx => s.next_ready h hx.plain (retain_nn _ _ _ _) (retain_le _ _ _ _)

def result (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (F : Sites.Family T (Place p) V) (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) :=
  s'.after (s.after (actualStart F N D₂) x) x'

def finalMass (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (F : Sites.Family T (Place p) V) (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) (o : T) :=
  (s.result s' F x x' o).value ∅

theorem final_nn (F : Sites.Family T (Place p) V) (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) (o : T) :
    0 ≤ s.finalMass s' F x x' o := (s.result s' F x x' o).nonneg ∅

theorem scaled_empty (F : Sites.Family T (Place p) V) (x : ∀ i, Ω i) (x' : ∀ i, Ω' i) :
    scaled F₀ (s.result s' F x x') ∅ = ∑ o, s.finalMass s' F x x' o := by
  simp [scaled,finalMass]

theorem final_avoids (hh : 0 < s.finalMass s' F x x' o) :
    0 < F.start N D₂ o ∧ ∀ a ∈ F.slots, F.bulk N D₂ (F.visit o a) →
      (∀ i, F.visit o a ∉ E.reserve i (x i)) ∧ (∀ i, F.visit o a ∉ E'.reserve i (x' i)) := by
  have hu := (s'.before_positive (W := s.after (actualStart F N D₂) x) (x := x') hh).1
  have he := (s.before_positive hu).1
  rw [actual_empty] at he
  exact ⟨he,fun a ha hb => ⟨s.avoids hu ha hb,s'.avoids hh ha hb⟩⟩

variable (hx' : s'.Success (s.actual_ready h hx) x')
include hx hx'

theorem result_upper (A : Finset (Place p × V)) :
    scaled F₀ (s.result s' F x x') A ≤ scaled F₀ (actualStart F N D₂) A + 2*cutoff N (3*D₂) := by
  unfold result
  linarith only [s.mass_upper h.ready hx A,s'.mass_upper _ hx' A]

theorem final_one :
    ∑ o, s.finalMass s' F x x' o ≤ 1 + 2*cutoff N (3*D₂) := by
  rw [← s.scaled_empty]
  exact (s.result_upper s' h hx hx' ∅).trans (add_le_add (actual_one _ _ _ _) le_rfl)

theorem final_sites (hl : 1 ≤ D₂) (v : V) :
    (∑ o, if visits F v o then s.finalMass s' F x x' o else 0) ≤
      2*max (F.site v) (cutoff N D₂) := by
  have he : scaled F₀ (Guards.restrict (s.result s' F x x') (visits F v)) ∅ =
      ∑ o, if visits F v o then s.finalMass s' F x x' o else 0 := by
    simp only [scaled,Guards.restrict,Prices.onlyIf,card_empty,pow_zero,one_mul,finalMass]
  rw [← he]
  unfold result
  linarith only [s.visits_upper _ hx v ∅,s'.visits_upper _ hx' v ∅,actual_visit F N D₂ F₀ v,
    s.twice hl,le_max_left (F.site v) (cutoff N D₂),le_max_right (F.site v) (cutoff N D₂)]

theorem final_lower (hd : δ ≤ 1/10) (hd' : δ' ≤ 1/10) (hl : 1 ≤ D₂)
    (hp : F.Prepared (p.radius+3) D₂ N) :
    1 - ∑ o, s.finalMass s' F x x' o ≤ cutoff N (2*D₂-3) + 2*cutoff N (3*D₂) +
      endError p.radius N D₂ ρ + endError p.radius N D₂ ρ' := by
  have hm := s.initial_ends h
  have h₁ := s.mass_lower _ hd hl hp hx (hm.weaken (by unfold cutoff; positivity))
  have he := s.deliver_sites h.ready hx.ends (retain_nn E F D₂ x) (retain_le E F D₂ x) hm
  have h₂ := s'.mass_lower _ hd' hl hp hx' he
  rw [actual_sum] at h₁
  rw [← s.scaled_empty]
  unfold result
  linarith only [h₁,h₂,hp.loss]

end Stage

end LinearCycles.Guards
end
