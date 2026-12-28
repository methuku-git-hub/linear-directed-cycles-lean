module

public import LinearCycles.ChargeSupport

/-! A paid test is determined by at most four nearby random variables. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable (C : Bool → ∀ e, Ω e → Prop)
  (y : (∀ e, Ω e) → Arc V → V)
  (s : (∀ e, Ω e) → Arc V → Arc V → Set V)

omit [Fintype V] in
theorem charge_depends (hw : LocalWalk y s X r) (d : ℝ) (i : TestId V) :
    Depends (extent X r i) (charge C y s X r Z W d i) := by
  intro x x' h
  by_cases hi : close X r i
  · rw [extent,ite_eq_left hi] at h
    have he (q : Turn V) (hq : ends q ⊆ vars i) :
        (live C Z W x q ↔ live C Z W x' q) ∧
        (failed X (y x) (s x) q ↔ failed X (y x') (s x') q) ∧
        s x q.1 q.2 = s x' q.1 q.2 := by
      have h₁ := h _ (hq ((ends_pair q _).mpr (Or.inl rfl)))
      have h₂ := h _ (hq ((ends_pair q _).mpr (Or.inr rfl)))
      simp only [live,failed,h₁,h₂,hw.point x x' _ h₁,hw.point x x' _ h₂,
        hw.sites x x' _ _ h₁ h₂,iff_self,and_self]
    rw [charge,ite_eq_left hi,charge,ite_eq_left hi]
    cases i with
    | inl q =>
      obtain ⟨hl,hf,_⟩ := he q (by exact Subset.rfl)
      simp only [prices,hl,hf]
    | inr p =>
      obtain ⟨ha,_,hb⟩ := he p.1 (subset_union_left)
      obtain ⟨hc,_,hd⟩ := he p.2 (subset_union_right)
      have hm : meets (s x) p.1 p.2 ↔ meets (s x') p.1 p.2 := by
        unfold meets
        rw [hb,hd]
      have h' := and_congr ha (and_congr hc hm)
      rw [prices,prices]
      by_cases hx : live C Z W x p.1 ∧ live C Z W x p.2 ∧ meets (s x) p.1 p.2
      · rw [ite_eq_left hx,ite_eq_left (h'.mp hx)]
      rw [ite_eq_right hx,ite_eq_right (mt h'.mpr hx)]
  simp [charge,hi]

omit [Fintype V] in
theorem close_of_common {i : TestId V} (v : V)
    (h : ∀ e ∈ vars i, ReachWithin (undirected X) (20*r) e.1 v) : close X r i := by
  intro e he f hf
  exact ((h e he).trans (reverse_underlying (h f hf))).mono (by omega)

omit [Fintype V] in
theorem single_close (hg : Span X (6*r) W) {q : Turn V} (hq : Legal Z W q) :
    close X r (.inl q) := by
  apply close_of_common q.1.2
  intro e he
  rcases (ends_pair q _).mp he with rfl|rfl
  · exact (hg.under _ _ ((mem_arcs _).mp hq.1).2).mono (by omega)
  rw [hq.2.2.1]
  exact .refl _ _

omit [Fintype V] in
theorem double_close (hw : LocalWalk y s X r) {x : ∀ e, Ω e} {q p : Turn V}
    (hm : meets (s x) q p) : close X r (.inr (q,p)) := by
  obtain ⟨_,_,_,_,v,ha,hb⟩ := hm
  apply close_of_common v
  have aux (a : Turn V) (ha : v ∈ s x a.1 a.2) (e : Arc V) (he : e ∈ ends a) :
      ReachWithin (undirected X) (20*r) e.1 v := by
    rcases (ends_pair a _).mp he with rfl|rfl
    · exact (hw.limit _ _ _ _ ha).1
    exact (hw.limit _ _ _ _ ha).2
  intro e he
  exact (mem_union.mp he).elim (aux q ha e) (aux p hb e)

end LinearCycles.Tests
end
