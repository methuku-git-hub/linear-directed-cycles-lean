module

public import LinearCycles.GuardRestriction

/-! Apply the individual tests at a site. An upper bound for the marked weights at the beginning of a stage gives the bound needed at every step of the end-loss argument. -/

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

variable {f : V → T → Prop}

def SiteBound (F₀ D₂ : ℕ) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)
    (f : V → T → Prop) (t : ℝ) :=
  ∀ v A, scaled F₀ (Guards.restrict W (f v)) A ≤ cutoff N D₂ + t

theorem SiteBound.weaken {t t' : ℝ} (h : SiteBound F₀ D₂ W f t) (ht : t ≤ t') :
    SiteBound F₀ D₂ W f t' :=
  fun v A => (h v A).trans (add_le_add le_rfl ht)

theorem Starts.site {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (h : Starts F₀ W) (hn : 1 ≤ (N:ℝ)) (hd : D₂ ≤ 10*F₀)
    (hm : ∀ v, scaled F₀ (Guards.restrict W (f v)) ∅ ≤ cutoff N D₂) :
    SiteBound F₀ D₂ W f 0 := by
  intro v A
  rw [add_zero]
  rcases A.eq_empty_or_nonempty with rfl|ha
  · exact hm _
  exact ((h.restrict (f v)).extra A (card_pos.mpr ha)).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn hd))

namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Ready F₀ W)
include s

theorem twice (hd : 1 ≤ D₂) : 2*cutoff N (3*D₂) ≤ cutoff N D₂ := by
  have hp := s.scale.pos
  have hN : (200:ℝ) ≤ N := by exact_mod_cast s.scale.large
  have hh := (by linarith : (2:ℝ) ≤ N).trans (le_self_pow₀ s.one (by omega : 2*D₂ ≠ 0))
  rw [cutoff,cutoff,show 3*D₂ = D₂+2*D₂ by omega,pow_add]
  field_simp
  exact hh

include h
theorem deliver_sites (hx : ∀ v, s.passed (h.restrict (f v)) x)
    (hu : ∀ o, 0 ≤ u o) (hu' : ∀ o, u o ≤ 1) (hm : SiteBound F₀ D₂ W f 0) :
    SiteBound F₀ D₂ (s.deliver W x hu) f (cutoff N (3*D₂)) := by
  intro v A
  rw [← s.deliver_restrict]
  refine (s.delivery_le _ x hu hu' A).trans ((s.upper _ (hx v) le_rfl A).trans ?_)
  exact add_le_add (by simpa using hm v A) le_rfl

theorem guard_ends (hd : 1 ≤ D₂)
    (hx : ∀ v, s.passed (h.restrict (fun o => v ∈ S₀ o)) x)
    (hm : SiteBound F₀ D₂ W (fun v o => v ∈ S₀ o) (cutoff N (3*D₂))) :
    endControl E J n F₀ D₂ W S₀ x := by
  intro j hj A v
  have he := s.upper _ (hx v) hj.le A
  rw [current,Finset.mul_sum] at he
  have hh := he.trans (add_le_add (hm v A) le_rfl)
  refine (le_of_eq ?_).trans (hh.trans (by linarith only [s.twice hd]))
  refine sum_congr rfl fun o _ => ?_
  rw [adjusted_restrict]
  by_cases h : v ∈ S₀ o <;> simp [h]

end Stage

end LinearCycles.Guards
end
