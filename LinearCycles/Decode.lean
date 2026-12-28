module

public import LinearCycles.Region

/-! Two cuts consistent with the same local data agree on all centers
in range. Rounding a score at each stored location supplies a starting bit. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}

structure Label (V : Type) (F : ℕ) where
  atSet : Finset V
  code : Record.Code V F
  high : Finset V
  color : Finset V

variable {F : ℕ} {D : Record.Decoder V} {L : ℝ} {Z S T : Finset V}
  {z w : V → ℝ} {A : Label V F}

structure Valid (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ)
    (Z : Finset V) (A : Label V F) (S : Finset V) (z : V → ℝ) : Prop where
  unit : ∀ v, 0 ≤ z v ∧ z v ≤ 1
  slow : Slow X z
  high : ∀ a ∈ A.atSet, a ∈ A.high ↔ 1/2 ≤ z a
  color : ∀ a ∈ A.atSet, a ∈ A.color ↔ a ∈ S
  cover : ∀ v, Near X (16*r) A.atSet v → middle (z v) → Record.marked D L A.code v
  accurate : ∀ v, Record.marked D L A.code v → |Record.score D A.code v - z v| ≤ 1/20
  ordinary : ∀ v ∈ Z, Near X (16*r) A.atSet v → v ∉ A.atSet → |bit S v - z v| ≤ 1/20

theorem agree (hs : Valid X r D L Z A S z) (ht : Valid X r D L Z A T w)
    (i : V) (hi : i ∈ Z) (h : Near X (16*r) A.atSet i) :
    i ∈ S ↔ i ∈ T := by
  by_cases he : i ∈ A.atSet
  · exact (hs.color _ he).symm.trans (ht.color _ he)
  refine same_bit ?_ (hs.ordinary _ hi h he) (ht.ordinary _ hi h he)
  obtain ⟨a,ha,hd⟩ := h
  have hb : 1/2 ≤ z a ↔ 1/2 ≤ w a := (hs.high a ha).symm.trans (ht.high a ha)
  apply propagate hs.slow ht.slow hd _ hs.unit ht.unit
  · intro v hv hm
    have hn : Near X (16*r) A.atSet v := ⟨a,ha,hv⟩
    have hx := hm.elim (hs.cover _ hn) (ht.cover _ hn)
    have h₁ := abs_le.mp (hs.accurate _ hx)
    have h₂ := abs_le.mp (ht.accurate _ hx)
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le]
  by_cases hp : 1/2 ≤ z a
  · constructor <;> linarith [hb.mp hp,hs.unit a,ht.unit a]
  have hq := mt hb.mpr hp
  constructor <;> linarith [hs.unit a,ht.unit a]

def recover (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ) (Z : Finset V)
    (A : Label V F) (i : V) : Prop :=
  ∃ S z, Valid X r D L Z A S z ∧ i ∈ S

theorem recovers (hs : Valid X r D L Z A S z) (i : V) (hi : i ∈ Z)
    (h : Near X (16*r) A.atSet i) :
    recover X r D L Z A i ↔ i ∈ S :=
  ⟨fun ⟨_,_,ht,e⟩ => (agree ht hs i hi h).mp e,fun e => ⟨S,z,hs,e⟩⟩

def side (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ) (Z : Finset V)
    (A : Label V F) (b : Prop) (i j : V) : Prop :=
  Near X (10*r) A.atSet i ∧ (recover X r D L Z A i ↔ b) ∧ (recover X r D L Z A j ↔ ¬b)

theorem recovers_side (hs : Valid X r D L Z A S z)
    (i j : V) (hi : i ∈ Z) (hj : j ∈ Z)
    (hd : ReachWithin (undirected X) (6*r) i j) (b : Prop) :
    side X r D L Z A b i j ↔
      Near X (10*r) A.atSet i ∧ (i ∈ S ↔ b) ∧ (j ∈ S ↔ ¬b) := by
  unfold side
  refine and_congr_right fun h => ?_
  rw [recovers hs i hi (h.mono (by omega)),recovers hs j hj (h.chain hd (by omega))]

end LinearCycles.Region
end
