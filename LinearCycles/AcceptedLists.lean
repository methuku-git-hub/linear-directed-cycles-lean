module

public import LinearCycles.TerminalLoad

/-! A hit is checked at each shared site. If it is an end for both lists, recording the accepted end prevents future draws. All other contacts must erase the affected waiting list. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {C : Finset I} {f : ∀ i, Ω i}

def hitAt (D : Lists I V Ω) (i : I) (a : Ω i) (j : I) (q : Ω j) (v : V) :=
  v ∈ D.sites i a ∧ v ∈ D.sites j q ∧ (v ∉ D.ends i ∨ v ∉ D.ends j)

def acceptedEnds (D : Lists I V Ω) (C : Finset I) (f : ∀ i, Ω i) :=
  C.biUnion fun i => (D.sites i (f i)).filter (· ∈ D.ends i)

def Step (D : Lists I V Ω) (s t : State I V Ω) := ∃ f : ∀ i, Ω i, D.Progress s t f

structure Acceptance (D : Lists I V Ω) (s t : State I V Ω) (C : Finset I) (f : ∀ i, Ω i) : Prop where
  inside : C ⊆ s.waiting
  waiting : t.waiting = s.waiting \ C
  ends : t.past = s.past ∪ D.acceptedEnds C f
  live : ∀ i ∈ C, 0 < D.eligible s i (f i)
  disjoint : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (D.sites i (f i)) (D.sites j (f j))
  support : ∀ j a, 0 < t.weight j a → 0 < s.weight j a
  erased : ∀ j ∈ t.waiting, ∀ a, 0 < t.weight j a → ∀ i ∈ C, ∀ v, ¬ D.hitAt j a i (f i) v

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem Acceptance.step (h : D.Acceptance s t C f) : D.Step s t := by
  have hc : s.waiting \ t.waiting = C := by
    rw [h.waiting]
    ext i
    simp only [mem_sdiff]
    have := @h.inside i
    tauto
  refine ⟨f,?_,?_,?_,?_,h.support,?_⟩
  · rw [h.waiting]
    exact sdiff_subset
  · rw [hc]
    exact h.live
  · rw [hc]
    exact h.disjoint
  · rw [h.ends]
    exact subset_union_left
  rw [hc]
  intro i hi j hj a ha
  obtain ⟨hp,hh⟩ := eligible_pos.mp ha
  refine disjoint_left.mpr fun v hv hv' => ?_
  have he : v ∈ D.ends j ∧ v ∈ D.ends i := by
    by_contra! he
    exact h.erased j hj a hp i hi v ⟨hv',hv,by tauto⟩
  apply hh v hv' he.1
  rw [h.ends]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv,he.2⟩⟩)

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem Step.lift (h : D.Step s t) (ht : D.solution t) : D.solution s := by
  obtain ⟨f,hf⟩ := h
  exact hf.lift ht

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem run_steps (D : Lists I V Ω) {T : Type} (state : T → State I V Ω)
    (valid : ℕ → T → Prop) {a : T} (ha : valid 0 a)
    (step : ∀ j < n, ∀ x, valid j x → ∃ y, valid (j+1) y ∧ D.Step (state x) (state y))
    (finish : ∀ y, valid n y → D.solution (state y)) : D.solution (state a) := by
  induction n with
  | zero => exact finish _ ha
  | succ n ih =>
    refine ih (fun j hj => step j (by omega)) ?_
    intro x hx
    obtain ⟨y,hy,hxy⟩ := step n (Nat.lt_succ_self _) x hx
    exact hxy.lift (finish y hy)

end Lists

end LinearCycles.ListChoice
end
