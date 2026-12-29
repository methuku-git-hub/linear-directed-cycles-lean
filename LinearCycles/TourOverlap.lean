module

public import LinearCycles.TourMetric

/-! The truncation of the distance costs at most one in the total overlap. The other contribution is bounded by counting slots before projection to distinct vertices. -/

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
theorem correction (q q' : p.Choice) :
    (∑ _ ∈ p.lists.foot q', ∑ _ ∈ p.lists.foot q, trialRate s.size 4) ≤ 1 := by
  simp only [sum_const,nsmul_eq_mul,trialRate]
  rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (pow_pos (zero_lt_one.trans_le
    (size_ge_one s)) 4),one_mul,show 4 = 2+2 from rfl,pow_add]
  exact_mod_cast Nat.mul_le_mul (p.square_card q') (p.square_card q)

theorem light_eq (N : ℕ) : Scheme.light N = Guards.bonus N := by
  rw [Scheme.light,Guards.bonus,show -(2:ℝ)/10000 = -(1/5000) by norm_num,
    Real.rpow_neg (by positivity)]

def overlap (q q' : p.Choice) := overlapSum (walkMetric ht e s.p s.w) ω (p.lists.foot q) id
  (p.piece q'.1).sites.slots ((p.piece q'.1).sites.visit q'.2.val)

def countCost (S₀ : Scheme V) (q q' : p.Choice) := Guards.bonus s.size *
  ((visitsIn (p.piece q'.1).sites.slots ((p.piece q'.1).sites.visit q'.2.val)
    (S₀.closeSet p.lists q)).card:ℝ)

include hS in
theorem cost_le (q q' : p.Choice) :
    S₀.interaction p.lists s.size q q' ≤ p.overlap q q' + 1 + p.countCost S₀ q q' := by
  rw [interaction_eq,sum_comm,light_eq]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.foot_visits _ _))
    (by unfold Guards.bonus; positivity))
  refine le_trans ?_ (add_le_add (p.foot_sum q'
    (softHits_nn (walkMetric ht e s.p s.w) ω (p.lists.foot q) id)) (p.correction q q'))
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [softHits,← sum_add_distrib,hS]
  exact sum_le_sum fun v _ => route_affinity _ ho _ (zero_lt_one.trans_le (size_ge_one s)) v z

include hS in
theorem exp_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (ha'' : a ≤ momentSlope ω t)
    (q q' : p.Choice) :
    exp (a * S₀.interaction p.lists s.size q q') ≤
      3 * ((p.piece q'.1).bonus ω (2*momentSlope ω t) (p.lists.foot q) id q'.2.val *
        (p.piece q'.1).smallFactor (S₀.closeSet p.lists q) q'.2.val) := by
  have h₁ : 0 ≤ p.overlap q q' := sum_nonneg fun _ _ => softHits_nn _ _ _ _ _
  have h₂ : 0 ≤ p.countCost S₀ q q' := by unfold countCost Guards.bonus; positivity
  change _ ≤ 3 * (exp (2*momentSlope ω t / 2 * p.overlap q q') * exp (p.countCost S₀ q q'))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
    (by positivity))
  rw [← exp_add,← exp_add,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (p.cost_le ho hS q q') ha.le).trans ?_
  linarith only [ha',mul_le_mul_of_nonneg_right ha'' h₁,mul_le_mul_of_nonneg_right ha' h₂]

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
