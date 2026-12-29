module

public import LinearCycles.FixedStretch
public import LinearCycles.ItineraryRange

/-! Distances to all slots of a supported word from any cut boundary. The bound uses the longest allowed word length and includes holds at both ends. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k n N : ℕ} {x : List (Letters X p)} {g : Aut X}
variable (hw : w ∈ domain (Edge X)) (hs : Supported ht e p.radius p.tags w x)
  (hn : x.length ≤ N) (hp : 2 ≤ N)

include hw hs hn

theorem word_distance (i j : ℕ) (g : Aut X) :
    ReachWithin (undirected X) (walkRange p N) (g • position ht e i x) (g • position ht e j x) := by
  have he (a : ℕ) : position ht e a x = position ht e (min a x.length) x := by
    by_cases h : a ≤ x.length
    · rw [min_eq_left h]
    rw [min_eq_right (le_of_not_ge h),position_full,position,List.take_of_length_le (le_of_not_ge h)]
  have hd (a b : ℕ) (ha : a ≤ b) (hb : b ≤ x.length) :
      ReachWithin (undirected X) (walkRange p N) (g • position ht e a x) (g • position ht e b x) :=
    (underlying (position_range hw hs ha hb g)).mono (Nat.mul_le_mul_right _ (by omega))
  rw [he i,he j]
  rcases le_total (min i x.length) (min j x.length) with h|h
  · exact hd _ _ h (min_le_right _ _)
  exact reverse_underlying (hd _ _ h (min_le_right _ _))

include hp

theorem word_slot (i : ℕ) (hj : j < x.length) (hk : k < p.radius+3) (g : Aut X) :
    ReachWithin (undirected X) (2*walkRange p N) (g • position ht e i x)
      (g • slotVisit ht e p j k x) := by
  have he := slot_forward hw (hs x[j] (List.getElem_mem hj)) (Nat.zero_le k)
  rw [Nat.sub_zero,slot] at he
  have hh := translate g (translate (frame ht e (x.take j)) (underlying he))
  rw [visit_letter _ _ hj]
  have hk' : k ≤ walkRange p N := by
    have := Nat.mul_le_mul_right (p.radius+1) hp
    unfold walkRange; omega
  exact ((word_distance hw hs hn i j g).trans hh).mono (by omega)

theorem stretch_distance (k : ℕ) (g : Aut X) (hl : i+j ≤ x.length) {v : V}
    (hv : v ∈ Selection.stretch ht e x i j) :
    ReachWithin (undirected X) (2*walkRange p N) (g • position ht e k x) (g • v) := by
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact (word_distance hw hs hn k a g).mono (by omega)
  obtain ⟨⟨a,l⟩,ha,rfl⟩ := mem_image.mp hv
  have he := (mem_Ico.mp (mem_product.mp ha).1).2
  simp only [slotMap,recording,one_smul]
  exact word_slot hw hs hn hp k (he.trans_le hl) l.isLt g

end LinearCycles.Pieces
end
