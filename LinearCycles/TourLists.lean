module

public import LinearCycles.RouteBounds
public import LinearCycles.TourRoot
public import LinearCycles.TourWeights
public import LinearCycles.TourCharges

/-! Each occurrence of a core is a separate family. Keep precisely the words of positive adjusted mass and delete reserved sites from their intersection sets. -/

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

abbrev Entry := Σ i : p.slots, s.Index (p.record i)
abbrev piece (a : p.Entry) := p.family a.1 a.2
abbrev weightAt (a : p.Entry) := p.mass a.1 a.2
abbrev Options (a : p.Entry) := {o : (p.piece a).words // 0 < p.weightAt a o}
abbrev Choice := Item p.Options

def free (a : p.Entry) (o : p.Options a) :=
  univ.filter (freeAt (p.piece a) o.val)

def lists : Lists p.Entry V p.Options where
  sites := p.free
  ends := fun a => (p.piece a).sites.middle s.size D₂
  strong := fun a v => v ∉ (p.piece a).sites.middle s.size D₂ ∨
    (p.piece a).sites.strong s.size d v
  covers := fun _ _ h => Or.inl h

def totalAt (a : p.Entry) := ∑ o, p.weightAt a o

def initial : State p.Entry V p.Options where
  waiting := univ
  past := ∅
  weight := fun a o => p.weightAt a o.val / p.totalAt a
  nonneg := fun _ o => div_nonneg o.property.le (sum_nonneg fun _ _ => (p.mass_bounds _ _ _).1)
  gone := fun i hi => (hi (mem_univ i)).elim

theorem free_iff {a : p.Entry} {o : p.Options a} :
    v ∈ p.lists.sites a o ↔ freeAt (p.piece a) o.val v := by simp [lists,free]

theorem free_mem {q : p.Choice} (hv : v ∈ p.lists.foot q) :
    Guards.visits (p.piece q.1).sites v q.2.val ∧ v ∉ (p.piece q.1).sites.reserved s.size :=
  p.free_iff.mp hv

theorem entry_sum (a : p.Entry) (f : (p.piece a).words → ℝ) :
    (∑ o : p.Options a, p.weightAt a o.val * f o.val) =
      ∑ o, p.weightAt a o * f o := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun o => 0 < p.weightAt a o)
    (fun o => p.weightAt a o * f o)]
  refine (add_zero _).symm.trans (congrArg (_ + ·) ?_)
  symm
  refine sum_eq_zero fun o _ => ?_
  have hn : p.weightAt a o.val = 0 :=
    le_antisymm (le_of_not_gt o.property) (p.mass_bounds _ _ _).1
  rw [hn,zero_mul]

theorem packing_of_choices (f : ∀ a, p.Options a)
    (hd : ∀ a b, a ≠ b → Disjoint (p.lists.sites a (f a)) (p.lists.sites b (f b))) :
    Nonempty p.Packing := by
  refine ⟨fun i l => (f ⟨i,l⟩).val, fun i l => (f ⟨i,l⟩).property,?_⟩
  intro i j l k v hv hw
  have he : (⟨i,l⟩ : p.Entry) = ⟨j,k⟩ := Classical.byContradiction fun hn =>
    disjoint_left.mp (hd _ _ hn) ((p.free_iff).mpr hv) ((p.free_iff).mpr hw)
  exact ⟨congrArg Sigma.fst he,congrArg (fun a : p.Entry => a.2.val) he⟩

end PairedTour
end Network
end Selection

end LinearCycles.Pieces
end
