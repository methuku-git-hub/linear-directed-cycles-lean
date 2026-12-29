module

public import LinearCycles.TourOverlap

/-! Initial exponential moments by family and by strong root, including the cost of the finite distance and the normalization of each list. -/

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
open ListChoice.Scheme
variable {A : ℝ} {S₀ : Scheme V}

variable (ho : 0 < ω) (hS : S₀.metric = routeGauge (walkMetric ht e s.p s.w) s.size ω
  (walk_light _ _ _ _) (walk_symm _ _ _ _) ho)
variable {a₀ : ℝ} (hM : M = visitLimit α u) (ha : 0 < a₀) (ha' : a₀ ≤ 1)
    (ha'' : a₀ ≤ momentSlope ω t)
theorem moment_margin (hs : s.Setup γ γ₀ D₂ F₀) :
    2 * (3 * (4 * (s.size:ℝ)^110)) ≤ (s.size:ℝ)^111 := by
  have hh : (24:ℝ) ≤ s.size := by exact_mod_cast (by have := hs.ready.last.high; omega : 24 ≤ s.size)
  rw [show 111 = 110+1 from rfl,pow_succ _ 110]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (s.size:ℝ)^110 by positivity)]

include he hm hS hM ha ha' ha''

theorem family_bound (q : p.Choice) (a : p.Entry)
    (hl : (S₀.closeSet p.lists q).card ≤ s.size^F₀) :
    (∑ q', Limits.family p.initial.item a q' *
      exp (a₀ * S₀.interaction p.lists s.size q q')) ≤ (s.size:ℝ)^111 := by
  refine le_trans (p.transfer_family he hm a _ (fun o =>
    3 * ((p.piece a).bonus ω (2*momentSlope ω t) (p.lists.foot q) id o *
      (p.piece a).smallFactor (S₀.closeSet p.lists q) o))
    (fun o => mul_nonneg (by norm_num) (mul_nonneg (exp_pos _).le (exp_pos _).le))
    (fun o => p.exp_le ho hS ha ha' ha'' q ⟨a,o⟩)) ?_
  refine le_trans ?_ (moment_margin hs)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.mass_moment he a.1 a.2
    (p.visits hM q) (p.square_card q) hl) (by norm_num))
  rw [Finset.mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [mul_left_comm,← mul_assoc (p.weightAt a o)]

theorem root_bound (q : p.Choice) (v : V)
    (hl : (S₀.closeSet p.lists q).card ≤ s.size^F₀) :
    (∑ q' ∈ pairRows p.lists (v,v), p.initial.item q' *
      exp (a₀ * S₀.interaction p.lists s.size q q')) ≤ (s.size:ℝ)^111 := by
  refine le_trans (p.transfer_roots he hm v v _ (fun b o =>
    3 * (expTest v ω (2*momentSlope ω t) (p.lists.foot q) id b o *
      b.smallFactor (S₀.closeSet p.lists q) o))
    (fun b o => mul_nonneg (by norm_num) (mul_nonneg (expTest_nn _ _ _ _ _ _ _) (exp_pos _).le))
    ?_) ?_
  · intro q' h
    rw [expTest,p.hit_one h.2.1,one_mul]
    exact p.exp_le ho hS ha ha' ha'' q q'
  refine le_trans ?_ (moment_margin hs)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.strong_moment he v
    (p.visits hM q) (p.square_card q) hl) (by norm_num))
  simp only [strongSum,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => sum_le_sum fun o _ => ?_
  rw [mul_left_comm]

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
