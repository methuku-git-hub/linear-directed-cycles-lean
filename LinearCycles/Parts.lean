module

public import LinearCycles.Decode

/-! Partition into components of mixed vertices and exceptional centers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} {X : Digraph V} {r : ℕ}

def step (X : Digraph V) (k : ℕ) (U : Finset V) : Digraph V :=
  fun a b => a ∈ U ∧ b ∈ U ∧ ReachWithin (undirected X) k a b

def Linked (X : Digraph V) (k : ℕ) (U : Finset V) :=
  ∀ a ∈ U, ∀ b ∈ U, Reachable (step X k U) a b

def cluster (X : Digraph V) (r : ℕ) (U : Finset V) (a : V) :=
  U.filter (Reachable (step X (40*r) U) a)

def parts (X : Digraph V) (r : ℕ) (U : Finset V) := U.image (cluster X r U)

variable {U P Q : Finset V} {a b : V} {k : ℕ}

theorem reverse {x y : V} (h : Reachable (step X k U) x y) :
    Reachable (step X k U) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨e.2.1,e.1,reverse_underlying e.2.2⟩ ih

theorem exists_part (ha : a ∈ U) : ∃ P ∈ parts X r U, a ∈ P :=
  ⟨cluster X r U a,mem_image_of_mem _ ha,mem_filter.mpr ⟨ha,.refl⟩⟩

theorem part_nonempty (h : P ∈ parts X r U) : P.Nonempty := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact ⟨u,mem_filter.mpr ⟨hu,.refl⟩⟩

theorem part_subset (h : P ∈ parts X r U) : P ⊆ U := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact filter_subset _ _

theorem part_closed (h : P ∈ parts X r U) (ha : a ∈ P) (hb : b ∈ U)
    (he : Reachable (step X (40*r) U) a b) : b ∈ P := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨hb,(mem_filter.mp ha).2.trans he⟩

theorem nearby_part (h : P ∈ parts X r U) (hb : b ∈ U)
    (he : Near X (40*r) P b) : b ∈ P := by
  obtain ⟨a,ha,he⟩ := he
  exact part_closed h ha hb (.single ⟨part_subset h ha,hb,he⟩)

theorem part_path (h : P ∈ parts X r U) (ha : a ∈ P) (hb : b ∈ P) :
    Reachable (step X (40*r) U) a b := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact (reverse (mem_filter.mp ha).2).trans (mem_filter.mp hb).2

theorem part_unique (hp : P ∈ parts X r U) (hq : Q ∈ parts X r U)
    (ha : a ∈ P) (hb : b ∈ Q) (he : ReachWithin (undirected X) (40*r) a b) :
    P = Q := by
  have hb' := nearby_part hp (part_subset hq hb) ⟨a,ha,he⟩
  exact Subset.antisymm
    (fun _ hv => part_closed hq hb (part_subset hp hv) (part_path hp hb' hv))
    (fun _ hv => part_closed hp hb' (part_subset hq hv) (part_path hq hb hv))

theorem part_linked (h : P ∈ parts X r U) : Linked X (40*r) P := by
  intro u hu v hv
  have aux (w) (he : Reachable (step X (40*r) U) u w) :
      Reachable (step X (40*r) P) u w ∧ w ∈ P := by
    induction he with
    | refl => exact ⟨.refl,hu⟩
    | tail p e ih =>
      have hf := part_closed h hu e.2.1 (p.tail e)
      exact ⟨.tail ih.1 ⟨ih.2,hf,e.2.2⟩,hf⟩
  exact (aux v (part_path h hu hv)).1

theorem move_linked (hp : Linked X (40*r) P)
    (cover : ∀ a ∈ P, Near X r Q a) (near : ∀ b ∈ Q, Near X r P b) :
    Linked X (42*r) Q := by
  intro u hu v hv
  obtain ⟨a,ha,heu⟩ := near u hu
  obtain ⟨b,hb,hev⟩ := near v hv
  have aux (w) (he : Reachable (step X (40*r) P) a w) :
      ∀ j ∈ Q, ReachWithin (undirected X) r w j → Reachable (step X (42*r) Q) u j := by
    induction he with
    | refl =>
      intro j hj he
      exact .single ⟨hu,hj,((reverse_underlying heu).trans he).mono (by omega)⟩
    | @tail i j _ e ih =>
      intro y hy hj
      obtain ⟨x,hx,hi⟩ := cover i e.1
      exact .tail (ih x hx (reverse_underlying hi)) ⟨hx,hy,
        ((hi.trans e.2.2).trans hj).mono (by omega)⟩
  exact aux b (hp _ ha _ hb) v hv hev

end LinearCycles.Region
end
