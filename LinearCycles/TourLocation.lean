module

public import LinearCycles.TourCenters

/-! The size and volume conditions for locations follow from subadditivity of logarithmic ball growth. Short routes in the comparison metric give paths in the underlying graph. -/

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
theorem region_size (G : s.Network γ γ₀ τ ξ) (v : V) :
    ((around X (100*(15*s.size^4)) v).card:ℝ) ≤ exp ((s.size:ℝ)^10) := by
  have hv : ((around X (100*s.size^4) v).card:ℝ) ≤ exp ((s.size:ℝ)^7) :=
    G.diffuse.ball_size ht v _ le_rfl
  rw [around,card_ball,← log_le_iff_le_exp
    (Nat.cast_pos.mpr (relationBall_card_bounds (undirected X) v _).1)] at hv ⊢
  have h (n : ℕ) : LinearCycles.growth (undirected X) v (n*(100*s.size^4)) ≤
      (n:ℝ)*(s.size:ℝ)^7 := by
    induction n with
    | zero => simp [LinearCycles.growth,relationBall]
    | succ n ih =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      exact (growth_subadd (underlying_vt ht) v _ _).trans (add_le_add ih hv)
  rw [show 100*(15*s.size^4) = 15*(100*s.size^4) by ring]
  refine (h 15).trans ?_
  exact (mul_le_mul_of_nonneg_right (by norm_num : ((15:ℕ):ℝ) ≤ 192)
    (by positivity)).trans (power_pay G.scales.large (by decide))

theorem located : p.places.Located p.lists s.size := by
  refine ⟨region_size G,?_,?_,?_⟩
  · intro v
    refine (Nat.cast_le.mpr (p.center_count v)).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have h : (18:ℝ) ≤ exp ((s.size:ℝ)^7) := by
      have hN : (200:ℝ) ≤ s.size := by exact_mod_cast G.scales.large
      have hu : (s.size:ℝ) ≤ (s.size:ℝ)^7 := le_self_pow₀ G.scales.one (by decide)
      linarith only [hN,hu,add_one_le_exp ((s.size:ℝ)^7)]
    refine (mul_le_mul (G.site_volume v) h (by norm_num) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [power_pay (k := 7) (l := 10) G.scales.large (by decide),
      show 0 ≤ (s.size:ℝ)^7 by positivity]
  · intro a v hv
    have hn := hs.ready.sites.pos
    exact p.center_near (lt_of_lt_of_le (by unfold cutoff; positivity)
      ((p.piece a).sites.mem_middle.mp hv).1).ne'
  exact fun a o v hv => p.center_near (p.site_positive hv).ne'

include hS in
theorem local_route (ho' : ω ≤ 1) (hr : 4*S₀.height ≤ ω*s.size)
    (v z : V) (hv : S₀.metric.dist v z ≤ 4*S₀.height) :
    ReachWithin (undirected p.places.graph) p.places.radius v z := by
  have hh : 4*(S₀.height:ℝ) < farRadius V s.size := by
    have hh := hr.trans (mul_le_of_le_one_left (Nat.cast_nonneg s.size) ho')
    have hu : (s.size:ℝ) ≤ (s.size:ℝ)^4 := le_self_pow₀ G.scales.one (by decide)
    unfold farRadius
    linarith only [hh,hu,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  rw [hS] at hv
  have h := short_route (walk_light ht e s.p s.w) ho (walk_symm _ _ _ _) hv hh
  have he := ((exp_le_exp.mpr (neg_le_neg ((div_le_iff₀' ho).mpr hr))).trans h)
  refine (local_metric s.valid ht e s.p.radius s.p.horizon s.p.tags he).mono ?_
  have ht := hs.ready.sites.large
  have hc : s.p.radius+3 ≤ s.size := by nlinarith
  have hd := Nat.mul_le_mul_left s.size hc
  change _ ≤ 15*s.size^4
  rw [← sq] at hd
  exact hd.trans ((Nat.pow_le_pow_right (by have := s.size_two; omega) (by decide : 2 ≤ 4)).trans
    (by omega))

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
