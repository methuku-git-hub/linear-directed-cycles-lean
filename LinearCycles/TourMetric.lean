module

public import LinearCycles.TourGrowth

/-! The truncated route distance gives the geometry for the comparison process. Normalizing each family costs a factor of two in the pair estimate. -/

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
theorem length (ha : ((u^60+3:ℕ):ℝ) ≤ A) (q : p.Choice) :
    ((p.lists.foot q).card:ℝ) ≤ A*s.size := by
  have hh := p.foot_card q
  rw [s.longest.plan.radius,mul_comm] at hh
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; gcongr)

include hS

theorem geometry (hM : M = visitLimit α u) (ho' : ω ≤ 1)
    (ha : 2 ≤ A) (ha' : 1/ω + 1 ≤ A) (ha'' : M ≤ A*ω)
    (hwide : 16*A ≤ S₀.width) (ho₀ : S₀.Ordered) (hb : HighBase A S₀.base) :
    S₀.Geometry p.lists A := by
  refine ⟨ho₀,hb,⟨ha,?_⟩,⟨hwide,?_⟩⟩
  · intro q v r hr
    rw [Scheme.inside,hS]
    exact route_growth _ ho _ (p.visits hM q) ha ha'' ho' s.size v hr
  intro v r hr
  rw [Scheme.vicinity,hS]
  exact route_volume _ ho _ (metric_volume ht e s.p.radius s.p.horizon s.p.tags s.w)
    ha ha' s.size v hr

theorem ends_covered (ho' : ω ≤ 1) (hb : FarBound s.p.radius D₂ s.size) :
    S₀.CoveredEnds p.lists (deepWidth s.size) := by
  intro a
  obtain ⟨x,y,hxy⟩ := p.covered hb a
  refine ⟨x,y,?_⟩
  intro v hv
  rw [hS]
  have hle := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (deepWidth s.size)) ho'
  rcases mem_union.mp (hxy hv) with h|h
  · exact .inl ((route_near _ ho _ _ (mem_filter.mp h).2).trans hle)
  exact .inr ((route_near _ ho _ _ (mem_filter.mp h).2).trans hle)

include he hm in
theorem pair_bound (hc : 0 ≤ c₀) (hb : 200*ω ≤ spreadRate α C) (v w : V) :
    (∑ q ∈ pairRows p.lists (v,w), p.initial.item q) ≤
      2*c₀ * exp (-(200*S₀.metric.dist v w)) + 2 * trialRate s.size J₀ := by
  have h₁ := route_bound (walk_light ht e s.p s.w) ho (walk_symm _ _ _ _) s.size v w
  have h₂ := route_decay (walk_light ht e s.p s.w) ho (walk_symm _ _ _ _) hb s.size v w
  rw [← hS] at h₁ h₂
  have h₃ := p.strong_pairs (div_nonneg (S₀.metric.nn v w) ho.le) h₁
  rw [cutoff_eq] at h₃
  rw [mul_assoc,← mul_add]
  exact (p.transfer_pair he hm v w).trans (mul_le_mul_of_nonneg_left (h₃.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h₂ hc) _)) (by norm_num))

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
