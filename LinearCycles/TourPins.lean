module

public import LinearCycles.TourNormalization

/-! The inflated site charges of the sampled cores give the pin budgets for selection. The caps are positive everywhere, including away from the ends. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}
variable {I : Type} {U : Finset I} {z : I → V} {S : Finset V}
open ListChoice
variable {q q' : p.Choice} {a' : p.Entry} {o : p.Options a'} {w : V}
    (hm : TourMargins s.size)
open ListChoice.Lists
variable {K : ℕ}

abbrev pinsAt (a : p.Entry) := (p.piece a).sites.charge s.size D₂

theorem size_ge_one (s : Selection ht e α ε C B u) : 1 ≤ (s.size:ℝ) := by
  exact_mod_cast (show 1 ≤ s.size by have := s.size_two; omega)

theorem cutoff_eq (N m : ℕ) : cutoff N m = trialRate N m := by simp [cutoff,trialRate]

theorem pin_value {a : p.Entry} (hv : v ∈ p.lists.ends a) :
    p.pinsAt a v = Sites.inflation s.size * (p.piece a).sites.site v :=
  ite_eq_left hv

theorem pin_site {a : p.Entry} (hv : v ∈ p.lists.ends a) :
    (p.piece a).sites.site v ≤ p.pinsAt a v := by
  rw [p.pin_value hv]
  exact le_mul_of_one_le_left ((p.piece a).sites.site_unit _).1
    (Real.one_le_rpow (size_ge_one s) (by norm_num))

theorem pin_lower {a : p.Entry} (hv : v ∈ p.lists.ends a) : trialRate s.size D₂ ≤ p.pinsAt a v :=
  (cutoff_eq _ _).symm.le.trans (((p.piece a).sites.mem_middle.mp hv).1.trans (p.pin_site hv))

theorem pin_weak (a : p.Entry) (v : V) (hv : ¬ p.lists.strong a v) :
    trialRate s.size d ≤ p.pinsAt a v := by
  have he : v ∈ p.lists.ends a := Classical.byContradiction fun h => hv (Or.inl h)
  exact (cutoff_eq _ _).symm.le.trans ((le_of_not_gt fun h => hv (Or.inr h)).trans (p.pin_site he))

theorem pin_peak (a : p.Entry) (v : V) : p.pinsAt a v ≤ pinPeak s.size := by
  by_cases hv : v ∈ p.lists.ends a
  · rw [p.pin_value hv]
    refine (mul_le_mul_of_nonneg_left ((p.piece a).sites.mem_middle.mp hv).2
      (by unfold Sites.inflation; positivity)).trans ?_
    have hn := hs.ready.sites.pos
    rw [Sites.inflation,reserveLevel,← rpow_neg hn.le,← rpow_add hn]
    exact rpow_le_rpow_of_exponent_le (size_ge_one s) (by norm_num)
  rw [show p.pinsAt a v = 0 from ite_eq_right hv]
  unfold pinPeak
  positivity

include hm in
theorem pins : p.lists.Pins p.pinsAt s.size where
  outside _ _ hv := ite_eq_right hv
  nn a v := by
    unfold pinsAt Sites.Family.charge
    split
    · exact mul_nonneg (by unfold Sites.inflation; positivity) ((p.piece a).sites.site_unit v).1
    exact le_rfl
  peak := p.pin_peak
  column v := by
    rw [Fintype.sum_sigma]
    exact p.site_total hm v
  row a := (p.site_data a).charges

def limits (K : ℕ) : Limits p.Entry V where
  size := s.size
  power := K
  fee := trialRate s.size (d/4)
  cap := fun a v => if v ∈ p.lists.ends a then p.pinsAt a v else trialRate s.size (D₂/2)
  large := size_ge_one s
  nonneg := by unfold trialRate; positivity
  positive a v := by
    have hn := hs.ready.sites.pos
    split
    next hv => exact lt_of_lt_of_le (by unfold trialRate; positivity) (p.pin_lower hv)
    unfold trialRate
    positivity

theorem cap_end {a : p.Entry} (hv : v ∈ p.lists.ends a) :
    (p.limits K).cap a v = p.pinsAt a v := ite_eq_left hv

theorem cap_bulk {a : p.Entry} (hv : v ∉ p.lists.ends a) :
    (p.limits K).cap a v = trialRate s.size (D₂/2) := ite_eq_right hv

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
