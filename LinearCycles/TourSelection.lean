module

public import LinearCycles.CalibrationScale

/-! Apply the full list selection theorem to the paired tour. A positive option is available in every family and the resulting disjoint choices give a packing. -/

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
open ListChoice ListChoice.Lists ListChoice.Scheme
namespace PairedTour
variable {G : s.Network γ γ₀ τ ξ} {ω t : ℝ} (P : Calibration α ω t u C)
    {hs : s.Setup γ γ₀ P.D₂ P.F₀} {hg : γ₀ ≤ 1}
    {ht' : MomentRate α (visitLimit α u) ω u C t}
    (p : G.PairedTour hs hg ht' P.d P.J₀ (P.c/2))
    {S₀ : Scheme V} (hS : S₀.metric = routeGauge (walkMetric ht e s.p s.w) s.size ω
      (walk_light _ _ _ _) (walk_symm _ _ _ _) P.pos)
    (hF : P.Fits s.size S₀) (hm : TourMargins s.size)
def process (S₀ : Scheme V) : Process p.Entry V p.Options :=
  ⟨p.lists,S₀,p.limits P.K,p.places,p.pinsAt,P.A,P.c,P.M,P.a,P.B₁,P.d,P.D₂⟩

include hS hF

theorem calibrated_geometry : S₀.Geometry p.lists P.A :=
  p.geometry P.pos hS rfl P.narrow P.large P.inverse P.growth
    (by rw [hF.width]; exact P.wide) hF.ordered (by rw [hF.base]; exact P.base)

theorem balls : S₀.CoveredEnds p.lists (deepWidth s.size) :=
  p.ends_covered P.pos hS P.narrow (by rw [s.longest.plan.radius]; exact hF.far)

theorem ends_few : S₀.FewEnds p.lists s.size :=
  (p.balls P hS hF).few (p.calibrated_geometry P hS hF).growth hF.deep hF.ends

include hm

theorem sized : (p.process P S₀).Sized := by
  refine ⟨P.slope,hF.controlled,?_,P.product,hF.loss,P.steps,P.room,rfl,hF.area,hF.endScale,
    hF.signal,hF.budget,hF.square,hF.high,p.calibrated_geometry P hS hF,p.length P.length,
    p.ends_few P hS hF,p.pins hm,p.cap_strong P.powers P.strong,p.pin_weak,
    fun a v hv => (p.cap_end hv).le,p.cap_outside P.powers P.K,p.located,
    p.local_route P.pos hS P.narrow hF.localRadius⟩
  change S₀.normalizationFactor P.A (mixedFactor P.A) ≤ P.M
  rw [normalizationFactor,countFactor,hF.width]
  exact P.costs

theorem initialized :
    (p.limits P.K).Start S₀ p.lists p.initial s.size P.K P.J₀ P.D₂ P.c P.a := by
  have hg := p.calibrated_geometry P hS hF
  have hl := p.close_count P.powers hm hg hF.loss.charge hF.loss.multiplier P.strong
  refine ⟨rfl,rfl,hF.enough,P.high,P.initial,P.enough,P.small,hF.controlled.2.2.2.1,
    hF.controlled.2.2.2.2.1,hF.ceiling,(p.ends_few P hS hF).short ?_,
    Limits.few_pins (p.balls P hS hF) hg.growth hF.deep hF.pins,p.initial_unit P.powers hm,
    ?_,fun a v hv => p.cap_bulk hv,p.end_load P.powers hm P.K,p.bulk_load P.powers hm,?_,
    fun q i => p.family_bound P.powers hm P.pos hS rfl P.slope P.unit P.moment q i (hl q),
    fun q v => p.root_bound P.powers hm P.pos hS rfl P.slope P.unit P.moment q v (hl q)⟩
  · intro q
    exact_mod_cast p.square_card q
  · intro a v hv
    rw [p.cap_end hv]
    exact p.pin_lower hv
  intro v z
  have h := p.pair_bound P.powers hm P.pos hS (half_pos P.density).le P.decay v z
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

theorem can_pack : Nonempty p.Packing := by
  let : ∀ i, Nonempty (p.Options i) := p.options_nonempty P.powers hm
  obtain ⟨f,_,hd⟩ := (p.sized P hS hF hm).disjoint_choice
    (s := p.initial) (J₀ := P.J₀) (p.initialized P hS hF hm) rfl rfl
  exact p.packing_of_choices f hd

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
