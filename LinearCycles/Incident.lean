module

public import LinearCycles.TwoColor

/-! A deterministic reduction from per-arc totals before exact balancing.
A failure costs k+1; an intersection costs one. The one possible
repetition in each row or column is treated separately. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]
open DirectedCycles

variable {V X : Type} (src dst : E → V) (required : E → Prop)
  (D : Digraph X) (point : E → X) (sites : E → E → Set X)

def incident (k : ℕ) (q : Cell E) :=
  if ∃ l, Piece D (sites q.1 q.2) (point q.1) (point q.2) l then
    (overlaps src dst sites q).card else k+1

omit [Fintype E] in
theorem expensive (U : Finset (Cell E)) (f : Cell E → ℕ)
    (a k : ℕ) (h : ∑ p ∈ U, f p ≤ a*(k+1)) :
    (U.filter (fun p => k < f p)).card ≤ a := by
  let H := U.filter fun p => k < f p
  apply le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [← smul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum (s := H)
    (fun p hp => Nat.succ_le_of_lt (mem_filter.mp hp).2))
    ((sum_le_sum_of_subset (filter_subset _ _)).trans h)

theorem incident_cycle (hE : 4 ≤ (univ.filter required).card)
    (hc : MandatoryCross src dst required) (hcut : CutCondition src dst required)
    (t M a k : ℕ) (ht : 4 ≤ t)
    (hd : ∀ j, t+1 ≤ (univ.filter fun i => src i = src j ∧ required i).card ∧
      (exits src (src j)).card ≤ M)
    (hr : ∀ i, (∑ q ∈ row (cells src dst) i, incident src dst D point sites k q) ≤ a*(k+1))
    (hv : ∀ j, (∑ q ∈ col (cells src dst) j, incident src dst D point sites k q) ≤ a*(k+1))
    (hb : 160*(a+1) ≤ t) (he : 1600*M*k ≤ t^2) :
    ∃ C : Cycle D, (univ.filter required).card ≤ C.length := by
  let f := incident src dst D point sites k
  let A := (cells src dst).filter fun q => q.1 = q.2 ∨ k < f q
  have ha (q) (hq : q ∈ cells src dst) (h : q ∉ A) :
      q.1 ≠ q.2 ∧ (∃ l, Piece D (sites q.1 q.2) (point q.1) (point q.2) l) ∧
      (overlaps src dst sites q).card ≤ k := by
    have hh := not_or.mp (fun e => h (mem_filter.mpr ⟨hq,e⟩))
    have hf := le_of_not_gt hh.2
    unfold f incident at hf
    split at hf
    · exact ⟨hh.1,by assumption,hf⟩
    · omega
  refine two_color src dst required D point sites hE hc hcut A t M (a+1) k ht hd
    ?_ ?_ hb he (fun q hq h => ⟨(ha q hq h).1,(ha q hq h).2.1⟩)
    (fun q hq h => (ha q hq h).2.2)
  · intro i
    have hs : row A i ⊆ ((row (cells src dst) i).filter fun q => k < f q) ∪ {(i,i)} := by
      intro q hq
      obtain ⟨hq,eq⟩ := mem_filter.mp hq
      obtain ⟨hq,he'|hu⟩ := mem_filter.mp hq
      · exact mem_union_right _ (mem_singleton.mpr (Prod.ext eq (he'.symm.trans eq)))
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,eq⟩,hu⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add (expensive _ f a k (hr i)) (by simp)))
  intro j
  have hs : col A j ⊆ ((col (cells src dst) j).filter fun q => k < f q) ∪ {(j,j)} := by
    intro q hq
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    obtain ⟨hq,he'|hu⟩ := mem_filter.mp hq
    · exact mem_union_right _ (mem_singleton.mpr (Prod.ext (he'.trans eq) eq))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,eq⟩,hu⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (expensive _ f a k (hv j)) (by simp)))

end LinearCycles.Tour
end
