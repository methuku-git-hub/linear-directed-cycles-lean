module

public import LinearCycles.Interchange

/-! Ordering exits in each fiber of the source map. Consecutive pairs with
a given parity have disjoint endpoints. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]
variable {V : Type} (src : E → V)

abbrev Fiber (src : E → V) (x : V) := {i // src i = x}

def rank (i : E) : ℕ :=
  (Fintype.equivFin (Fiber src (src i)) ⟨i,rfl⟩).val

theorem rank_eq {i : E} {x : V} (hi : src i = x) :
    rank src i = (Fintype.equivFin (Fiber src x) ⟨i,hi⟩).val := by subst x; rfl

theorem rank_injective {i j : E} (he : src i = src j) (h : rank src i = rank src j) :
    i = j := by
  rw [rank_eq src he,rank_eq src (rfl : src j = src j)] at h
  exact congrArg Subtype.val ((Fintype.equivFin (Fiber src (src j))).injective (Fin.ext h))

theorem rank_below (i : E) (k : ℕ) (hk : k ≤ rank src i) :
    ∃ j, src j = src i ∧ rank src j = k := by
  let f := Fintype.equivFin (Fiber src (src i))
  let a : Fin (Fintype.card (Fiber src (src i))) := ⟨k,hk.trans_lt (f ⟨i,rfl⟩).isLt⟩
  let j := f.symm a
  refine ⟨j.val,j.property,?_⟩
  rw [rank_eq src j.property]
  exact congrArg Fin.val (f.apply_symm_apply a)

def pairs (b : ℕ) : Finset (E × E) :=
  univ.filter fun p => src p.1 = src p.2 ∧ rank src p.2 = rank src p.1 + 1 ∧
    rank src p.1 % 2 = b

theorem pairs_separate (b : ℕ) : Separate (pairs src b) := by
  intro p hp q hq i hi hj
  obtain ⟨he,ha,hb⟩ := (mem_filter.mp hp).2
  obtain ⟨he',ha',hb'⟩ := (mem_filter.mp hq).2
  have hs₁ : src i = src p.1 := by rcases hi with rfl|rfl; rfl; exact he.symm
  have hs₂ : src i = src q.1 := by rcases hj with rfl|rfl; rfl; exact he'.symm
  have hl : rank src i = rank src p.1 ∨ rank src i = rank src p.2 :=
    Or.imp (congrArg _) (congrArg _) hi
  have hr : rank src i = rank src q.1 ∨ rank src i = rank src q.2 :=
    Or.imp (congrArg _) (congrArg _) hj
  exact Prod.ext (rank_injective src (hs₁.symm.trans hs₂) (by omega))
    (rank_injective src (he.symm.trans (hs₁.symm.trans (hs₂.trans he'))) (by omega))

def Near (k : ℕ) (i j : E) := src i = src j ∧ rank src i ≤ rank src j + k ∧
  rank src j ≤ rank src i + k

theorem moves_near {b : ℕ} {i j : E} (h : Moves (pairs src b) i j) : Near src 1 i j := by
  rcases h with rfl | ⟨p,hp,hi,hj⟩
  · simp [Near]
  obtain ⟨he,ha,_⟩ := (mem_filter.mp hp).2
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> unfold Near <;>
    exact ⟨by first | rfl | exact he | exact he.symm,by omega,by omega⟩

theorem near_trans {i j k : E} {a b : ℕ} (h : Near src a i j) (h' : Near src b j k) :
    Near src (a+b) i k := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨h₄,h₅,h₆⟩ := h'
  exact ⟨h₁.trans h₄,by omega,by omega⟩

theorem near_card (i : E) : (univ.filter (Near src 2 i)).card ≤ 5 := by
  let s := univ.filter (Near src 2 i)
  have h : Set.InjOn (rank src) ↑s := by
    intro a ha b hb he
    exact rank_injective src ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1) he
  have he : s.image (rank src) ⊆ Icc (rank src i - 2) (rank src i + 2) := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    obtain ⟨_,h₁,h₂⟩ := (mem_filter.mp ha).2
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hu := card_le_card he
  rw [card_image_of_injOn h,Nat.card_Icc] at hu
  change s.card ≤ 5
  omega

end LinearCycles.Tour
end
