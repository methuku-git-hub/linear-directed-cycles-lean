module

public import LinearCycles.BoundaryPoints

/-! Localizing the arc lists specified by each component's label. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}
open Kernel
variable {Z S P : Finset V} {W : Kernel V} {B : ℝ} {z : V → ℝ}

def supports (P : Finset V) (z : V → ℝ) := P.filter fun v => middle (z v)

def exceptional (P Z S : Finset V) (W : Kernel V) (B : ℝ) :=
  P.filter (exception Z S W B)

variable {F : ℕ} {A : Label V F} {D : Record.Decoder V} {L : ℝ}

def attach (P Z S : Finset V) (W : Kernel V) (B : ℝ) (z : V → ℝ) (C : Record.Code V F) :
    Label V F :=
  let U := Record.sites C ∪ exceptional P Z S W B
  ⟨U,C,U.filter (fun v => 1/2 ≤ z v),U ∩ S⟩

structure Carries (X : Digraph V) (r : ℕ) (P : Finset V) (A : Label V F) : Prop where
  out : ∀ v ∈ P, Near X r A.atSet v
  back : ∀ a ∈ A.atSet, Near X r P a

theorem represented (hP : P ∈ parts X r (special Z S W B z))
    (hL : 0 < L) (C : Record.Code V F)
    (hc : Record.Describes D z (supports P z) L C)
    (he : ∀ a ∈ Record.sites C, Near X r P a)
    (hd : ∀ v a, D.h v a ≠ 0 → ReachWithin (undirected X) r a v) :
    Carries X r P (attach P Z S W B z C) := by
  constructor
  · intro v hv
    rcases (mem_filter.mp (part_subset hP hv)).2 with hm|hx
    · obtain ⟨a,ha,hw⟩ := Record.nearby D hL (hc.covers v (mem_filter.mpr ⟨hv,hm⟩))
      exact ⟨a,mem_union_left _ ha,hd _ _ hw⟩
    exact .of_mem (mem_union_right _ (mem_filter.mpr ⟨hv,hx⟩))
  intro a ha
  exact (mem_union.mp ha).elim (he a) fun h => .of_mem (mem_filter.mp h).1

theorem attached_valid (hP : P ∈ parts X r (special Z S W B z))
    (hz : Smooth X Z S W B z) (C : Record.Code V F)
    (hc : Record.Describes D z (supports P z) L C)
    (h : Carries X r P (attach P Z S W B z C)) :
    Valid X r D L Z (attach P Z S W B z C) S z := by
  have same (v : V) (hn : Near X (16*r) (attach P Z S W B z C).atSet v)
      (hv : v ∈ special Z S W B z) : v ∈ P :=
    nearby_part hP hv (hn.via h.back (by omega))
  refine ⟨hz.unit,hz.slow,?_,?_,?_,hc.accurate,?_⟩
  · intro a ha
    exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨ha,hx⟩⟩
  · intro a ha
    exact ⟨fun hx => (mem_inter.mp hx).2,fun hx => mem_inter.mpr ⟨ha,hx⟩⟩
  · intro v hn hm
    exact hc.covers v (mem_filter.mpr ⟨same v hn
      (mem_filter.mpr ⟨mem_univ _,Or.inl hm⟩),hm⟩)
  intro i hi hn ha
  exact hz.ordinary i hi (fun he => ha (mem_union_right _ (mem_filter.mpr
    ⟨same i hn (mem_filter.mpr ⟨mem_univ _,Or.inr he⟩),he⟩)))

omit [Fintype V] in
theorem Carries.linked (h : Carries X r P A) {U : Finset V} (hp : P ∈ parts X r U) :
    Linked X (42*r) A.atSet := move_linked (part_linked hp) h.out h.back

omit [Fintype V] in
theorem Carries.nonempty (h : Carries X r P A) {U : Finset V} (hp : P ∈ parts X r U) :
    A.atSet.Nonempty := by
  obtain ⟨a,ha⟩ := part_nonempty hp
  obtain ⟨v,hv,_⟩ := h.out a ha
  exact ⟨v,hv⟩

omit [Fintype V] in
theorem Carries.unique {Q U : Finset V} {A' : Label V F}
    (h : Carries X r P A) (h' : Carries X r Q A')
    (hp : P ∈ parts X r U) (hq : Q ∈ parts X r U)
    (i : V) (hi : Near X (10*r) A.atSet i) (hi' : Near X (10*r) A'.atSet i) :
    P = Q := by
  obtain ⟨a,ha,hea⟩ := hi.via h.back (le_refl _)
  obtain ⟨b,hb,heb⟩ := hi'.via h'.back (le_refl _)
  exact part_unique hp hq ha hb ((hea.trans (reverse_underlying heb)).mono (by omega))

theorem partition (hz : Smooth X Z S W B z) (hg : Span X (6*r) W)
    (f : Finset V → Label V F)
    (h : ∀ P ∈ parts X r (special Z S W B z), Carries X r P (f P))
    {i j : V} (hi : i ∈ Z) (hj : j ∈ Z) (hw : W i j ≠ 0) (hc : ¬(i ∈ S ↔ j ∈ S)) :
    ∃! P, P ∈ parts X r (special Z S W B z) ∧ Near X (10*r) (f P).atSet i := by
  obtain ⟨a,ha,he⟩ := crossing_near hz hg hi hj hw hc
  obtain ⟨P,hp,hpa⟩ := exists_part (X := X) (r := r) ha
  have hp' : Near X (10*r) (f P).atSet i := ((h P hp).out a hpa).chain he (by omega)
  exact ⟨P,⟨hp,hp'⟩,fun Q hq => (h Q hq.1).unique (h P hp) hq.1 hp i hq.2 hp'⟩

end LinearCycles.Region
end
