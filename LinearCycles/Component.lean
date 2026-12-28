module

public import LinearCycles.Undirected

/-! Restriction of a finite vertex-transitive digraph to the component of
a path. Length of a path here counts arcs. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {D : Digraph V}

theorem reverse_reach (ht : VertexTransitive D) {a b : V} (h : Reachable D a b) :
    Reachable D b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (arc_reachable_reverse ht h).trans ih

abbrev Part (D : Digraph V) (x : V) := {y : V // Reachable D x y}

def component (D : Digraph V) (x : V) : Digraph (Part D x) := fun a b => D a.val b.val

theorem component_transitive (ht : VertexTransitive D) (x : V) :
    VertexTransitive (component D x) := by
  intro a b
  obtain ⟨g,hg⟩ := ht a.val b.val
  have he (z : V) : Reachable D x z ↔ Reachable D x (g.toEquiv z) := by
    have h₁ : Reachable D x z ↔ Reachable D a.val z :=
      ⟨fun h => (reverse_reach ht a.property).trans h,fun h => a.property.trans h⟩
    have h₂ : Reachable D x (g.toEquiv z) ↔ Reachable D b.val (g.toEquiv z) :=
      ⟨fun h => (reverse_reach ht b.property).trans h,fun h => b.property.trans h⟩
    rw [h₁,h₂,← hg,g.reachable_iff]
  exact ⟨⟨g.toEquiv.subtypeEquiv he,fun _ _ => g.map_arc _ _⟩,Subtype.ext hg⟩

theorem component_connected (ht : VertexTransitive D) (x : V) :
    Connected (component D x) := by
  apply stronglyConnected_connected
  intro a b
  have lift (z : V) (h : Reachable D a.val z) :
      ∀ hz : Reachable D x z, Reachable (component D x) a ⟨z,hz⟩ := by
    induction h with
    | refl => exact fun _ => .refl
    | tail h e ih => exact fun _ => (ih (a.property.trans h)).tail e
  exact lift _ ((reverse_reach ht a.property).trans b.property) b.property

omit [Fintype V] in
theorem path_stays {x y : V} (P : SimplePath D x y) (z : V) (hz : z ∈ P.vertices) :
    Reachable D x z := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  clear hz
  induction i with
  | zero =>
    have h := P.head
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi,Option.some.injEq] at h
    rw [h]; exact .refl
  | succ i ih => exact (ih (by omega)).tail (P.chain.getElem i hi)

theorem path_order {x y : V} (P : SimplePath D x y) :
    P.vertices.length ≤ Nat.card (Part D x) := by
  have h : (↑P.vertices.toFinset : Set V) ⊆ {z | Reachable D x z} :=
    fun z hz => path_stays P z (List.mem_toFinset.mp hz)
  have ht := Set.ncard_le_ncard h
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup P.nodup,← Nat.card_coe_set_eq] at ht
  exact ht

def circumference (D : Digraph V) : ℕ :=
  Nat.findGreatest (fun k => ∃ C : Cycle D, C.length = k) (Fintype.card V)

def longestPath (D : Digraph V) : ℕ :=
  Nat.findGreatest (fun k => ∃ x y, ∃ P : SimplePath D x y, P.length = k) (Fintype.card V)

theorem cycle_le_circumference (C : Cycle D) : C.length ≤ circumference D :=
  Nat.le_findGreatest C.length_le_card ⟨C,rfl⟩

theorem ratio_for_path {δ : ℝ} (hδ : 0 < δ) {x y : V} (P : SimplePath D x y)
    (h : 2 ≤ Nat.card (Part D x) → ∃ C : Cycle (component D x),
      δ * (Nat.card (Part D x) : ℝ) ≤ C.length) :
    δ * P.length ≤ (circumference D : ℝ) := by
  have hh := path_order P
  by_cases h₂ : 2 ≤ Nat.card (Part D x)
  · obtain ⟨C,hC⟩ := h h₂
    have hm := cycle_le_circumference
      (C.map (E := D) (Function.Embedding.subtype _) (fun _ _ e => e))
    have hl : P.length ≤ Nat.card (Part D x) := (Nat.sub_le _ _).trans hh
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hδ.le).trans
      (hC.trans (by exact_mod_cast (show C.length ≤ circumference D from hm)))
  have hz : P.length = 0 := by unfold SimplePath.length; omega
  simp [hz]

/-- The conclusion includes empty and edgeless graphs. -/
theorem path_consequence_of_local {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : V, 2 ≤ Nat.card (Part D x) → ∃ C : Cycle (component D x),
      δ * (Nat.card (Part D x) : ℝ) ≤ C.length) :
    (longestPath D : ℝ) ≤ δ⁻¹ * circumference D := by
  rw [le_inv_mul_iff₀ hδ]
  by_cases hp : 0 < longestPath D
  · unfold longestPath at hp ⊢
    obtain ⟨_,_,hn,he⟩ := Nat.findGreatest_pos.mp hp
    obtain ⟨x,y,P,hP⟩ := Nat.findGreatest_spec
      (P := fun k => ∃ x y, ∃ P : SimplePath D x y, P.length = k) hn he
    rw [← hP]
    exact ratio_for_path hδ P (h x)
  rw [show longestPath D = 0 by omega]
  simp

theorem path_consequence {δ : ℝ} (hδ : 0 < δ) (h : LinearBound δ)
    (hl : Loopless D) (ht : VertexTransitive D) :
    (longestPath D : ℝ) ≤ δ⁻¹ * circumference D :=
  path_consequence_of_local hδ fun x h₀ =>
    h (Part D x) (component D x) h₀ (fun a => hl a.val)
      (component_connected ht x) (component_transitive ht x)

end LinearCycles
end
