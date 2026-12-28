module

public import LinearCycles.TourScale

/-! Converting bounds on the total incident charges into the number of
bad partners per arc. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type}
open Tour

variable {E : Type} [Fintype E] (src dst : E → V) (X : Digraph V)
  (point : E → V) (sites : E → E → Set V)

def failed (q : Cell E) :=
  q.1 ≠ q.2 ∧ ¬∃ l, Piece X (sites q.1 q.2) (point q.1) (point q.2) l

def heavy (d : ℝ) (q : Cell E) :=
  d/10^6 < ((overlaps src dst sites q).card : ℝ)

def bad (d : ℝ) :=
  (cells src dst).filter fun q =>
    q.1 = q.2 ∨ failed X point sites q ∨ heavy src dst sites d q

theorem mem_bad (d : ℝ) (q : Cell E) :
    q ∈ bad src dst X point sites d ↔ q ∈ cells src dst ∧
      (q.1 = q.2 ∨ failed X point sites q ∨ heavy src dst sites d q) := mem_filter

def Few (d : ℝ) (S : Finset (Cell E)) :=
  ((S.filter (failed X point sites)).card : ℝ) ≤ d/10^6 ∧
    (∑ q ∈ S, ((overlaps src dst sites q).card : ℝ)) ≤ d^2/10^12

theorem bad_bound {d : ℝ} (hd : 10^6 ≤ d) (i : E)
    (G S : Finset (Cell E)) (hs : G ⊆ S)
    (hf : Few src dst X point sites d S)
    (he : ∀ q ∈ G, q ∈ bad src dst X point sites d ∧ (q.1 = q.2 → q = (i,i))) :
    (G.card : ℝ) ≤ d/1000 := by
  let T := S.filter (heavy src dst sites d)
  let Y := S.filter (failed X point sites)
  have hu : G ⊆ {(i,i)} ∪ (Y ∪ T) := by
    intro q hq
    obtain ⟨hb,ht⟩ := he q hq
    rcases (mem_filter.mp hb).2 with h | h | h
    · exact mem_union_left _ (mem_singleton.mpr (ht h))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs hq,h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hs hq,h⟩))
  have hx : (G.card : ℝ) ≤ 1 + ((Y.card : ℝ)+T.card) := by
    have hg := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add (Nat.le_refl _) (card_union_le _ _)))
    rw [card_singleton] at hg
    exact_mod_cast hg
  have hy : (Y.card : ℝ) ≤ d/10^6 := hf.1
  have h₀ : 0 < d := by linarith
  have ht : (T.card : ℝ)*(d/10^6) ≤ d^2/10^12 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ q ∈ T, ((overlaps src dst sites q).card : ℝ)) ?_ ?_
    · exact sum_le_sum fun _ h => le_of_lt (mem_filter.mp h).2
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans hf.2
  have ht' : (T.card : ℝ) ≤ d/10^6 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < d/10^6)
    exact ht.trans_eq (by ring)
  linarith

theorem few_row {d : ℝ} (hd : 10^6 ≤ d) (i : E)
    (hf : Few src dst X point sites d (row (cells src dst) i)) :
    ((row (bad src dst X point sites d) i).card : ℝ) ≤ d/1000 := by
  refine bad_bound src dst X point sites hd i _ _ ?_ hf ?_
  · intro q hq
    obtain ⟨h,e⟩ := (at_row _ _ _).mp hq
    exact (at_row _ _ _).mpr ⟨(mem_filter.mp h).1,e⟩
  intro q hq
  obtain ⟨h,e⟩ := (at_row _ _ _).mp hq
  exact ⟨h,fun he => Prod.ext e (he.symm.trans e)⟩

theorem few_col {d : ℝ} (hd : 10^6 ≤ d) (i : E)
    (hf : Few src dst X point sites d (col (cells src dst) i)) :
    ((col (bad src dst X point sites d) i).card : ℝ) ≤ d/1000 := by
  refine bad_bound src dst X point sites hd i _ _ ?_ hf ?_
  · intro q hq
    obtain ⟨h,e⟩ := (at_col _ _ _).mp hq
    exact (at_col _ _ _).mpr ⟨(mem_filter.mp h).1,e⟩
  intro q hq
  obtain ⟨h,e⟩ := (at_col _ _ _).mp hq
  exact ⟨h,fun he => Prod.ext (he.trans e) e⟩

end LinearCycles.Tests
end
