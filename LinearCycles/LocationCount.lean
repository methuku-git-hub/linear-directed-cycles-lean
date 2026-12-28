module

public import LinearCycles.Spell

/-! Counting possible sets of locations by walks of fixed length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}

def words (X : Digraph V) (k : ℕ) : ℕ → V → Finset (List V)
  | 0,_ => {[]}
  | n+1,v => (around X k v).biUnion fun w =>
      (words X k n w).image (List.cons w)

theorem words_mem (v : V) (l : List V) (hl : reads (ReachWithin (undirected X) r) v l) :
    l ∈ words X r l.length v := by
  induction l generalizing v with
  | nil => simp [words]
  | cons a l ih =>
    rw [List.length_cons,words]
    exact mem_biUnion.mpr ⟨a,mem_around.mpr hl.1,mem_image.mpr ⟨l,ih a hl.2,rfl⟩⟩

theorem words_bound {m : ℕ} (hm : ∀ v, (around X r v).card ≤ m) (n : ℕ) (v : V) :
    (words X r n v).card ≤ m^n := by
  induction n generalizing v with
  | zero => simp [words]
  | succ n ih =>
    rw [words,pow_succ']
    refine le_trans card_biUnion_le ?_
    refine le_trans (b := ∑ _w ∈ around X r v, m^n) ?_ ?_
    · exact sum_le_sum fun w _ => card_image_le.trans (ih w)
    simpa using Nat.mul_le_mul_right (m^n) (hm v)

def locationSets (X : Digraph V) (r s : ℕ) (v : V) :=
  (words X (100*r) (2*s-1) v).image List.toFinset

theorem loc_mem {U : Finset V} (hu : Linked X (42*r) U) {s : ℕ} (hs : U.card = s)
    (v : V) (hv : Near X (100*r) U v) :
    U ∈ locationSets X r s v := by
  have hu' : Linked X (100*r) U := by
    intro a ha b hb
    have he := hu a ha b hb
    induction he with
    | refl => exact .refl
    | tail _ e ih => exact .tail (ih e.1) ⟨e.1,e.2.1,e.2.2.mono (by omega)⟩
  obtain ⟨l,hl,he,hn⟩ := spell hu' v hv
  have hm := words_mem v l hl
  rw [show l.length = 2*s-1 by omega] at hm
  exact mem_image.mpr ⟨l,hm,he⟩

theorem loc_bound {m : ℕ} (hm : ∀ v, (around X (100*r) v).card ≤ m)
    (s : ℕ) (v : V) :
    (locationSets X r s v).card ≤ m^(2*s) := by
  have hp : 1 ≤ m :=
    (card_pos.mpr (show (around X (100*r) v).Nonempty from
      ⟨v,mem_around.mpr (.refl _ _)⟩)).trans_le (hm v)
  exact (card_image_le.trans (words_bound hm _ _)).trans
    (Nat.pow_le_pow_right hp (Nat.sub_le _ _))

end LinearCycles.Region
end
