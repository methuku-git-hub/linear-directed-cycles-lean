module

public import LinearCycles.TourCloseSet
public import LinearCycles.SeedRange
public import LinearCycles.MetricLocality

/-! Locate the list for each occurrence at the tail of its first arc. Unique arcs and the width of a turn bound the number of families with the same center. -/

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

def places : Places p.Entry V where
  graph := X
  radius := 15*s.size^4
  center a := (p.arc a.1).1

theorem center_count (v : V) :
    (univ.filter fun a => p.places.center a = v).card ≤ (s.nearSites v).card * 18 := by
  rw [← card_range 18,← card_product]
  refine card_le_card_of_injOn (fun a : p.Entry => ((p.arc a.1).2,a.2.val)) ?_ ?_
  · intro a ha
    have hv : (p.arc a.1).1 = v := (mem_filter.mp ha).2
    have hh : ReachWithin (undirected X) (6*s.size^4) (p.arc a.1).1 (p.arc a.1).2 :=
      short_arc s.turn.paths G.frame G.rates p.draws.data.first.support
        (active_pair (p.original a.1)).2.1
    rw [hv] at hh
    have hw := s.width (p.record a.1)
    change Fintype.card (Fin (s.cores (p.record a.1)).length) ≤ 18 at hw
    rw [Fintype.card_fin] at hw
    exact mem_product.mpr ⟨mem_around.mpr (hh.mono (by omega)),
      mem_range.mpr (a.2.isLt.trans_le hw)⟩
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj hab
  have hi' : (p.arc i).1 = v := (mem_filter.mp hi).2
  have hj' : (p.arc j).1 = v := (mem_filter.mp hj).2
  obtain rfl : i = j := p.unique_arc (Prod.ext (hi'.trans hj'.symm) (congrArg Prod.fst hab))
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd hab))

theorem center_near {a : p.Entry} (hv : (p.piece a).sites.site v ≠ 0) :
    ReachWithin (undirected X) p.places.radius (p.places.center a) v :=
  reverse_underlying (G.tails_close p.draws.data.first.support (p.original a.1) (i := a.2) hv _
    ((ends_pair _ _).mpr (Or.inl rfl)))

theorem site_positive {a : p.Entry} {o : p.Options a}
    (hv : v ∈ p.lists.sites a o) : 0 < (p.piece a).sites.site v := by
  have h := (p.free_iff.mp hv).1
  unfold Sites.Family.site Law.mean
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun b =>
    (p.piece a).sites.law.mass b *
      throughSite (p.piece a).sites.slots ((p.piece a).sites.visit b) v)
      (fun b _ => mul_nonneg ((p.piece a).sites.law.nonneg _) (throughSite_unit _ _ _).1)
      (mem_univ o.val))
  unfold Guards.visits at h
  rw [throughSite,ite_eq_left h,mul_one]
  exact p.original_live a o

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
