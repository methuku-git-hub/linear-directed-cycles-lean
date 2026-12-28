module

public import LinearCycles.Law

/-! A stopped maximal inequality on a finite space. The step on which a
previously valid bound first fails is included. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical

variable {Ω : Type} [Fintype Ω]

theorem mono_support (p : Law Ω) {f g : Ω → ℝ}
    (h : ∀ x, p.mass x ≠ 0 → f x ≤ g x) : p.mean f ≤ p.mean g := by
  apply Finset.sum_le_sum
  intro i _
  by_cases he : p.mass i = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_left (h i he) (p.nonneg _)

def crossed (ok B : ℕ → Ω → Prop) (j : ℕ) (x : Ω) :=
  ∃ k < j, ok k x ∧ B (k+1) x

def cost (ok B : ℕ → Ω → Prop) (z : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) (x : Ω) : ℝ :=
  if crossed ok B j x then c else if ok j x then z j x else 0

theorem maximal (p : Law Ω) (K : ℕ → Ω → Law Ω) (n : ℕ)
    (ok B : ℕ → Ω → Prop) (z : ℕ → Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (ht : ∀ j < n, ∀ f, p.mean (fun x => (K j x).mean f) = p.mean f)
    (hs : ∀ j < n, ∀ x y, (K j x).mass y ≠ 0 →
      ((ok (j+1) y → ok j x) ∧ ∀ i ≤ j, (ok i y ↔ ok i x) ∧ (B i y ↔ B i x)))
    (hz : ∀ j ≤ n, ∀ x, 0 ≤ z j x) (hi : ∀ x, z 0 x ≤ 1)
    (hb : ∀ j < n, ∀ x, ok j x → B (j+1) x → c ≤ z (j+1) x)
    (hd : ∀ j < n, ∀ x, ok j x → (K j x).mean (z (j+1)) ≤ z j x) :
    p.prob (crossed ok B n) ≤ 1 / c := by
  have step (j : ℕ) (hj : j < n) (x : Ω) :
      (K j x).mean (cost ok B z c (j+1)) ≤ cost ok B z c j x := by
    have eq (y : Ω) (hy : (K j x).mass y ≠ 0) :
        crossed ok B (j+1) y ↔ crossed ok B j x ∨ (ok j x ∧ B (j+1) y) := by
      have h := (hs j hj x y hy).2
      constructor
      · rintro ⟨k,hk,ho,he⟩
        by_cases e : k = j
        · subst k; exact .inr ⟨(h j le_rfl).1.mp ho,he⟩
        exact .inl ⟨k,by omega,(h k (by omega)).1.mp ho,(h (k+1) (by omega)).2.mp he⟩
      rintro (⟨k,hk,ho,he⟩ | ⟨ho,he⟩)
      · exact ⟨k,by omega,(h k (by omega)).1.mpr ho,(h (k+1) (by omega)).2.mpr he⟩
      exact ⟨j,by omega,(h j le_rfl).1.mpr ho,he⟩
    by_cases he : crossed ok B j x
    · rw [cost,ite_eq_left he]
      refine (mono_support (K j x) (g := fun _ => c) ?_).trans_eq (mean_const _ c)
      intro y hy
      rw [cost,ite_eq_left ((eq y hy).mpr (.inl he))]
    rw [cost,ite_eq_right he]
    by_cases ho : ok j x
    · rw [ite_eq_left ho]
      refine le_trans (mono_support _ ?_) (hd j hj x ho)
      intro y hy
      rw [cost]
      split
      next h =>
        exact hb j hj y (((hs j hj x y hy).2 j le_rfl).1.mpr ho)
          (((eq y hy).mp h).resolve_left he).2
      split
      · exact le_rfl
      exact hz _ hj y
    rw [ite_eq_right ho,← (K j x).mean_const 0]
    apply mono_support
    intro y hy
    have hy' := mt (hs j hj x y hy).1 ho
    simp [cost,eq y hy,hy',ho,he]
  have bound (j : ℕ) (hj : j ≤ n) : p.mean (cost ok B z c j) ≤ 1 := by
    induction j with
    | zero =>
      refine (p.mono (g := fun _ => 1) ?_).trans_eq (p.mean_const 1)
      intro x
      simp only [cost,crossed,Nat.not_lt_zero, false_and,exists_const,ite_false]
      split
      · exact hi x
      norm_num
    | succ j ih =>
      rw [← ht j hj]
      exact (p.mono (step j hj)).trans (ih (by omega))
  rw [le_div_iff₀ hc,prob,← scale_right]
  refine (p.mono ?_).trans (bound n le_rfl)
  intro x
  by_cases h : crossed ok B n x
  · simp [cost,h]
  simp only [cost,ite_eq_right h,zero_mul]
  split
  · exact hz n le_rfl x
  exact le_rfl

end LinearCycles.Law
end
