module

public import LinearCycles.FirstExperiment

/-! For a legal pair of distinct arcs the expected charge of the retained draw is exactly the two-arc tally. All zero cases are included in the law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)

def pick (T : Triple V) (q : Turn V) (y z : Choice X) (s : Seed V A) : Option A :=
  if ∃ d, color X d q.1 y then
    if ∃ d, color X d q.2 z then
      if T (endpoint q.1 y) q.1.2 (endpoint q.2 z) = 0 then none
      else s (endpoint q.1 y,endpoint q.2 z)
    else none
  else none

def record (Z : Finset V) (W : Kernel V) (T : Triple V) (q : Turn V) (x : Draw X A) :=
  if Legal Z W q then pick T q (choices x q.1) (choices x q.2) (seeds x q) else none

def cost (Z : Finset V) (W : Kernel V) (T : Triple V) (q : Turn V) (f : A → ℝ) :=
  (independent (sample P a)).mean (fun x => Paths.extend f (record Z W T q x))

theorem cost_off (hn : ¬ Legal Z W q) (T : Triple V) (f : A → ℝ) :
    cost P a Z W T q f = 0 := by
  simp only [cost,record,ite_eq_right hn,Paths.extend,Law.mean_const]

theorem pick_mean (T : Triple V) (q : Turn V) (f : A → ℝ) (y z : Choice X) :
    (seedLaw P).mean (fun s => Paths.extend f (pick T q y z s)) =
      weigh X q (fun u v _ => bridgeCost P T f u q.1.2 v) y z := by
  by_cases h₁ : ∃ d, color X d q.1 y
  · by_cases h₂ : ∃ d, color X d q.2 z
    · by_cases h₃ : T (endpoint q.1 y) q.1.2 (endpoint q.2 z) = 0
      · simp [pick,h₁,h₂,h₃,weigh,bridgeCost,Paths.extend]
      simp only [pick,h₁,h₂,h₃,↓reduceIte,weigh,bridgeCost]
      exact seed_mean P _ _ _
    simp [pick,h₁,h₂,weigh,Paths.extend]
  simp [pick,h₁,weigh,Paths.extend]

theorem cost_on (hl : Legal Z W q) (T : Triple V) (f : A → ℝ) :
    cost P a Z W T q f = tally p J (bridgeCost P T f) q := by
  have hd := hl.2.2.2
  have hh := both_mean X a q hd (fun u v _ => bridgeCost P T f u q.1.2 v)
  rw [pair_mean _ _ _ hd] at hh
  simp only [Law.mean_const] at hh
  simp only [cost,record,ite_eq_left hl]
  rw [turn_mean P a hd (fun y z s => Paths.extend f (pick T q y z s))]
  simp_rw [pick_mean]
  exact hh

end LinearCycles.Sampling
end
