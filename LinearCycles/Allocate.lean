module

public import LinearCycles.Products

/-! Greedy allocation of nonnegative weights. A choice has capacity one,
shared among all tests containing it. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J : Type} (U : I → Finset J)
variable [Fintype I]

def through (a : I → ℝ) (j : J) := ∑ i with j ∈ U i, a i

structure Feasible (b a : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ a i
  bound : ∀ i, a i ≤ b i
  capacity : ∀ j, through U a j ≤ 1

def Full (b a : I → ℝ) (i : I) :=
  a i = b i ∨ ∃ j ∈ U i, through U a j = 1

def addAt (a : I → ℝ) (i : I) (δ : ℝ) (k : I) :=
  a k + if k = i then δ else 0

theorem add_cost (a : I → ℝ) (i : I) (δ : ℝ) (j : J) :
    through U (addAt a i δ) j = through U a j + if j ∈ U i then δ else 0 := by
  simp [addAt,through,sum_add_distrib]

theorem increase {b a : I → ℝ} (h : Feasible U b a) (i : I) :
    ∃ a', Feasible U b a' ∧ Full U b a' i ∧ ∀ k, Full U b a k → Full U b a' k := by
  let S := insert (b i - a i) ((U i).image fun j => 1 - through U a j)
  have hn : S.Nonempty := insert_nonempty _ _
  let δ := S.min' hn
  have hd : δ ∈ S := min'_mem S hn
  have hp : 0 ≤ δ := by
    rcases mem_insert.mp hd with e | he
    · rw [e]; exact sub_nonneg.mpr (h.bound i)
    obtain ⟨j,_,e⟩ := mem_image.mp he
    rw [← e]; exact sub_nonneg.mpr (h.capacity j)
  have hi : δ ≤ b i - a i := min'_le S _ (mem_insert_self _ _)
  have hc (j : J) (hj : j ∈ U i) : δ ≤ 1 - through U a j :=
    min'_le S _ (mem_insert_of_mem (mem_image_of_mem _ hj))
  let a' := addAt a i δ
  have h' : Feasible U b a' := by
    constructor
    · intro k
      unfold a' addAt
      exact add_nonneg (h.pos k) (by split <;> simp [hp])
    · intro k
      unfold a' addAt
      split
      next e => subst k; linarith
      simpa using h.bound k
    · intro j
      unfold a'
      rw [add_cost]
      split
      next hj => linarith [hc j hj]
      simpa using h.capacity j
  refine ⟨a',h',?_,?_⟩
  · rcases mem_insert.mp hd with e | he
    · left
      simp only [a',addAt,ite_true,e]
      ring
    obtain ⟨j,hj,he'⟩ := mem_image.mp he
    exact Or.inr ⟨j,hj,by unfold a'; rw [add_cost,ite_eq_left hj,← he']; ring⟩
  intro k hk
  rcases hk with e | ⟨j,hj,he⟩
  · left
    apply le_antisymm (h'.bound k)
    rw [← e]
    exact le_add_of_nonneg_right (by split <;> simp [hp])
  right
  refine ⟨j,hj,le_antisymm (h'.capacity j) ?_⟩
  rw [← he]
  unfold a'
  rw [add_cost]
  exact le_add_of_nonneg_right (by split <;> simp [hp])

theorem fill (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ a, Feasible U b a ∧ ∀ i, Full U b a i := by
  have aux (S : Finset I) : ∃ a, Feasible U b a ∧ ∀ i ∈ S, Full U b a i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,⟨fun _ => le_rfl,hb,by simp [through]⟩,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨a,ha,he⟩ := ih
      obtain ⟨a',h,h',hk⟩ := increase U ha i
      exact ⟨a',h,fun k hm => (mem_insert.mp hm).elim (fun e => e.symm ▸ h')
        (fun h => hk k (he k h))⟩
  simpa using aux univ

theorem delete (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ a, Feasible U b a ∧
      ∀ j, through U a j < 1 →
        (∑ i with j ∈ U i ∧ (∀ k ∈ U i, through U a k < 1), b i) < 1 := by
  obtain ⟨a,h,he⟩ := fill U b hb
  refine ⟨a,h,fun j hj => lt_of_le_of_lt ?_ hj⟩
  have ht (i : I) (hi : ∀ k ∈ U i, through U a k < 1) : b i = a i :=
    (he i).elim Eq.symm (fun ⟨k,hk,e⟩ => ((hi k hk).ne e).elim)
  refine le_trans (sum_congr rfl (g := a) (fun i hi => ht i (mem_filter.mp hi).2.2)).le ?_
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hi).2.1⟩) (fun i _ _ => h.pos i)

end LinearCycles.Allocation
end
