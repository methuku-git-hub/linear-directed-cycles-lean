module

public import LinearCycles.TourRoots
public import LinearCycles.SiteBalls

/-! Each unreserved footprint is an image of a subset of the original slots. Projecting the linear visit estimate gives a single comparison list for every occurrence. -/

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

def visitLimit (α : ℝ) (u : ℕ) := ((gapStart u:ℝ)+2/(α/4000))*((u^60+3:ℕ):ℝ)

theorem foot_image (q : p.Choice) :
    p.lists.foot q ⊆ (p.piece q.1).sites.slots.image ((p.piece q.1).sites.visit q.2.val) := by
  intro v hv
  exact mem_image.mpr (p.free_mem hv).1

theorem foot_card (q : p.Choice) :
    (p.lists.foot q).card ≤ s.size * (s.p.radius+3) :=
  (card_le_card (p.foot_image q)).trans (card_image_le.trans (p.site_data q.1).count)

theorem square_card (q : p.Choice) : (p.lists.foot q).card ≤ s.size^2 := by
  exact_mod_cast hs.ready.sites.slots (p.foot_card q)

theorem foot_sum (q : p.Choice) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ v ∈ p.lists.foot q, f v ≤
      ∑ a ∈ (p.piece q.1).sites.slots, f ((p.piece q.1).sites.visit q.2.val a) :=
  (sum_le_sum_of_subset_of_nonneg (p.foot_image q) (fun v _ _ => hf v)).trans
    (sum_image_le_of_nonneg fun v _ => hf v)

theorem foot_visits (q : p.Choice) (S : Finset V) :
    (p.lists.foot q ∩ S).card ≤
      (visitsIn (p.piece q.1).sites.slots ((p.piece q.1).sites.visit q.2.val) S).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := (p.piece q.1).sites.visit q.2.val))
  intro v hv
  obtain ⟨hz,hs'⟩ := mem_inter.mp hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (p.foot_image q hz)
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hs'⟩,rfl⟩

theorem visits (hM : M = visitLimit α u) (q : p.Choice) :
    LinearVisits (walkMetric ht e s.p s.w) (p.lists.foot q) id M := by
  have hu := (p.piece q.1).block.admissible (s.live _) (p.original_live _ q.2)
  have h₀ : ((s.p.cutoff:ℝ)+2/s.p.beta)*((s.p.radius+3:ℕ):ℝ) = visitLimit α u := by
    rw [s.longest.plan.cutoff,s.longest.plan.radius,s.longest.plan.beta]
    rfl
  rw [h₀] at hu
  conv => rhs; rw [hM]
  intro v t hu'
  refine le_trans (Nat.cast_le.mpr ?_) (hu v t hu')
  simpa only [id_eq,visitsIn,← filter_mem_eq_inter] using! p.foot_visits q
    (near (walkMetric ht e s.p s.w) v t)

theorem covered (hb : FarBound s.p.radius D₂ s.size) (a : p.Entry) :
    TwoBalls (walkMetric ht e s.p s.w) (p.lists.ends a) (deepWidth s.size) :=
  ((p.piece a).block.nonbulk_balls (s.live _) (p.piece a).bounds hb hs.ready.sites
    (s.length_le _) (p.piece a).frame).mono sdiff_subset

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
