module

public import LinearCycles.SlotLink

/-! Exterior classes determine all visits in both end segments. The right segment is read in the frame determined at its first vertex. -/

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
variable {s} {v v' : V}
open Guards Cuts Extraction Encounters Sampling.Returns

variable {p : Plan} {x y : List (Letters X p)} {i j m k : ℕ}

omit [Fintype V] in
theorem right_record (hi : i+j ≤ x.length) (hm : x.length-j ≤ m) (hl : m < x.length) (k : ℕ) :
    shift ht e (exterior ht e i j x).base •
        slotVisit ht e p (m-(x.length-j)) k (exterior ht e i j x).right =
      slotVisit ht e p m k x := by
  simp only [exterior,outsideData,cut_prefix _ (by omega : i ≤ x.length-j)]
  rw [visit_subword ht e hm hl le_rfl,part,List.take_length]
  exact aligned_visit _ _ _ _ _ _

omit [Fintype V] in
theorem outer_equal (h : exterior ht e i j x = exterior ht e i j y) (hn : x.length = y.length)
    (hi : i+j ≤ x.length) (hl : m < x.length) (hm : m < i ∨ x.length-j ≤ m) (k : ℕ) :
    slotVisit ht e p m k x = slotVisit ht e p m k y := by
  rcases hm with hm|hm
  · have he := congrArg (fun z => z.left.take (m+1)) h
    simp only [exterior,outsideData,List.take_take,min_eq_left (show m+1 ≤ i from hm)] at he
    rw [slotVisit,slotVisit,he]
  rw [← right_record (ht := ht) (e := e) hi hm hl k,h,hn]
  exact right_record (by omega) (by omega) (by omega) k

namespace Core
variable (b : s.Core) {o o' : b.words} {a : Place s.p}

theorem exterior_eq (ho : o ∈ b.key.val.2) (ho' : o' ∈ b.key.val.2)
    (ha : a.1 < b.R) (hx : a ∉ b.sites.slots) :
    coreMap ht e b.frame o a = coreMap ht e b.frame o' a := by
  have he : exterior ht e b.left b.right (List.ofFn o.2) =
      exterior ht e b.left b.right (List.ofFn o'.2) :=
    congrArg Prod.snd (b.block.same o ho o' ho')
  have hh : ¬(b.left ≤ a.1 ∧ a.1 < b.R-b.right) :=
    fun hd => hx (mem_product.mpr ⟨mem_Ico.mpr hd,mem_univ _⟩)
  refine congrArg (b.frame • ·) (outer_equal (m := a.1) he (by simp) ?_ ?_ ?_ a.2.val)
  · rw [List.length_ofFn]
    exact b.bounds.2.2.1.le
  · rw [List.length_ofFn]
    exact ha
  rw [List.length_ofFn]
  change a.1 < b.left ∨ b.R-b.right ≤ a.1
  omega

theorem outer_stamp (ho : o ∈ b.key.val.2) (ha : a.1 < b.R) (hx : a ∉ b.sites.slots)
    (j : s.lastCut b.idx) : coreMap ht e b.frame o a ∈ (Constituent.exterior b j).stamps := by
  rw [b.exterior_eq ho b.canonical_mem ha hx,Constituent.exterior_mem]
  left
  simp only [coreMap,slotMap,recording,inv_smul_smul]
  by_cases hl : a.1 < b.left
  · exact mem_union_left _ (stretch_slot (Nat.zero_le _) (by omega) a.2)
  have hr : b.R-b.right ≤ a.1 :=
    le_of_not_gt fun h => hx (mem_product.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt hl,h⟩,mem_univ _⟩)
  exact mem_union_right _ (stretch_slot hr (by omega) a.2)

end Core
end Selection

end LinearCycles.Pieces
end
