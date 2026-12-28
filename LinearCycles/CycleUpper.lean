module

public import LinearCycles.Projection
public import LinearCycles.HoneycombTour
public import LinearCycles.HoneycombCayley

/-! Upper bounds and the only exceptional case for the even-m bound. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb

variable {m h : ℕ}

namespace Polygon
variable {E : ℕ → Vertex m} (P : Polygon E h)
include P

theorem injective : Function.Injective (fun i : Fin h => (E i.val).1) := by
  have hd : ∀ i j, i < j → j < h → (E i).1 ≠ (E j).1 := by
    intro i j hij hj he
    apply P.simple i (j-i) (by omega) (by omega)
    rw [Nat.add_sub_of_le hij.le,he]
  intro i j he
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact (hd _ _ a j.isLt he).elim
  · exact Fin.ext a
  · exact (hd _ _ a i.isLt he.symm).elim

theorem card_bound [NeZero m] : h ≤ 2*m^2 := by
  have hb := Fintype.card_le_of_injective _ P.injective
  simpa [Node,Cell,ZMod.card,sq] using hb

theorem even : Even h := by
  have he : ∀ i, (E (2*i)).1.1 = (E 0).1.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,show 2*i+2 = 2*i+1+1 by rfl,P.side,P.side,ih,Bool.not_not]
  rcases Nat.even_or_odd h with a|⟨k,hk⟩
  · exact a
  have hf : (E h).1.1 = (E 0).1.1 := by rw [show E h = E 0 by simpa using P.per 0]
  rw [hk,P.side,he] at hf
  cases hb : (E 0).1.1 <;> simp [hb] at hf

end Polygon

theorem five_upper (hm : 2 ≤ m) (C : Cycle (graph m)) :
    C.length ≤ 5*m^2+3 := by
  have hp : 4 ≤ m^2 := by nlinarith
  let _ : NeZero m := ⟨by omega⟩
  by_cases hl : 7 ≤ C.length
  · obtain ⟨E,h,P,hL⟩ := projection hl
    have hb := P.card_bound
    have ht := (abs_le.mp P.turn_bound.1).2
    omega
  omega

theorem exceptional (hm : 2 ≤ m) (C : Cycle (graph m)) (hb : 5*m^2 < C.length) :
    ∃ E : ℕ → Vertex m, Polygon E (2*m^2) ∧ offset E (2*m^2) = 0 := by
  have hp : 4 ≤ m^2 := by nlinarith
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨E,h,P,hL⟩ := projection (C := C) (by omega)
  have he : h = 2*m^2 := by
    obtain ⟨k,hk⟩ := P.even
    have hi := P.card_bound
    have ht := (abs_le.mp P.turn_bound.1).2
    omega
  subst h
  refine ⟨E,P,?_⟩
  by_contra h
  have := P.turn_bound.2 h
  omega

theorem construction (m : ℕ) (hm : 2 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (X : Digraph V),
      Fintype.card V = 6*m^2 ∧ Loopless X ∧ Connected X ∧ VertexTransitive X ∧
      TwoGenerator X ∧ (∃ C : Cycle X, C.length = 5*m^2) ∧
      ∀ C : Cycle X, C.length ≤ 5*m^2+3 := by
  let _ : NeZero m := ⟨by omega⟩
  exact ⟨Vertex m,inferInstance,graph m,size,loopless,connected,transitive,cayley,
    five_cycle hm,five_upper hm⟩

end LinearCycles.Honeycomb
