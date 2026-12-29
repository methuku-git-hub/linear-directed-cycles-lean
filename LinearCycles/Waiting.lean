module

public import LinearCycles.FinalChoice

/-! State of the list problem. Keep weights on the original lists and exclude end contacts only at the draw. An extension condition records precisely what a round must preserve. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

structure State (I V : Type) (Ω : I → Type) where
  waiting : Finset I
  past : Finset V
  weight : ∀ i, Ω i → ℝ
  nonneg : ∀ i a, 0 ≤ weight i a
  gone : ∀ i, i ∉ waiting → ∀ a, weight i a = 0

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}

def clear (D : Lists I V Ω) (s : State I V Ω) (i : I) (a : Ω i) :=
  ∀ v ∈ D.sites i a, v ∈ D.ends i → v ∉ s.past

def eligible (D : Lists I V Ω) (s : State I V Ω) (i : I) (a : Ω i) :=
  if D.clear s i a then s.weight i a else 0

def amount (D : Lists I V Ω) (s : State I V Ω) (i : I) := ∑ a, D.eligible s i a

def solution (D : Lists I V Ω) (s : State I V Ω) :=
  ∃ f : ∀ i, Ω i, (∀ i ∈ s.waiting, 0 < D.eligible s i (f i)) ∧
    ∀ i ∈ s.waiting, ∀ j ∈ s.waiting, i ≠ j → Disjoint (D.sites i (f i)) (D.sites j (f j))

structure Progress (D : Lists I V Ω) (s t : State I V Ω) (f : ∀ i, Ω i) : Prop where
  smaller : t.waiting ⊆ s.waiting
  chosen : ∀ i ∈ s.waiting \ t.waiting, 0 < D.eligible s i (f i)
  apart : ∀ i ∈ s.waiting \ t.waiting, ∀ j ∈ s.waiting \ t.waiting, i ≠ j →
    Disjoint (D.sites i (f i)) (D.sites j (f j))
  past : s.past ⊆ t.past
  positive : ∀ i a, 0 < t.weight i a → 0 < s.weight i a
  erased : ∀ i ∈ s.waiting \ t.waiting, ∀ j ∈ t.waiting, ∀ a, 0 < D.eligible t j a →
    Disjoint (D.sites i (f i)) (D.sites j a)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem eligible_le (D : Lists I V Ω) (s : State I V Ω) (i : I) (a : Ω i) :
    0 ≤ D.eligible s i a ∧ D.eligible s i a ≤ s.weight i a := by
  unfold eligible
  split <;> simp [s.nonneg]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem eligible_pos {a : Ω i} :
    0 < D.eligible s i a ↔ 0 < s.weight i a ∧ D.clear s i a := by
  unfold eligible
  split <;> rename_i h <;> simp [h]

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem Progress.lift {f : ∀ i, Ω i} (h : D.Progress s t f) (ht : D.solution t) : D.solution s := by
  obtain ⟨g,hg,hd⟩ := ht
  refine ⟨fun i => if i ∈ t.waiting then g i else f i,?_,?_⟩
  · intro i hi
    dsimp only
    split
    next hh =>
      obtain ⟨hp,hc⟩ := eligible_pos.mp (hg i hh)
      exact eligible_pos.mpr ⟨h.positive _ _ hp,fun v hv he hx => hc _ hv he (h.past hx)⟩
    next hh => exact h.chosen _ (mem_sdiff.mpr ⟨hi,hh⟩)
  intro i hi j hj hij
  dsimp only
  split <;> split
  · exact hd i (by assumption) j (by assumption) hij
  · rename_i ha hb
    exact (h.erased j (mem_sdiff.mpr ⟨hj,hb⟩) i ha _ (hg _ ha)).symm
  · rename_i ha hb
    exact h.erased i (mem_sdiff.mpr ⟨hi,ha⟩) j hb _ (hg _ hb)
  · rename_i ha hb
    exact h.apart i (mem_sdiff.mpr ⟨hi,ha⟩) j (mem_sdiff.mpr ⟨hj,hb⟩) hij

end Lists

end LinearCycles.ListChoice
end
