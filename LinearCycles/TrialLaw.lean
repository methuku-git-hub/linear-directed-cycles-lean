module

public import LinearCycles.RejectDegree
public import LinearCycles.ChargedSum

/-! An inactive symbol and one outcome per original list. Families that have left the process are always inactive. -/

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
variable {p : ℝ}

def offered (D : Lists I V Ω) (i : I) : Option (Ω i) → Finset V
  | none => ∅
  | some a => D.sites i a

def active (x : ∀ i, Option (Ω i)) := univ.filter fun i => x i ≠ none

structure Trial (D : Lists I V Ω) (s : State I V Ω) (p : ℝ) : Prop where
  ample : D.Ample s
  pos : 0 < p
  small : p ≤ 1

namespace Trial
variable (h : D.Trial s p)

def law (h : D.Trial s p) (i : I) : Law (Option (Ω i)) where
  mass
    | none => if i ∈ s.waiting then 1-p else 1
    | some a => if hi : i ∈ s.waiting then p * (h.ample.law ⟨i,hi⟩).mass a else 0
  nonneg
    | none => by dsimp only; split <;> [exact sub_nonneg.mpr h.small; exact zero_le_one]
    | some a => by dsimp only; split <;> [exact mul_nonneg h.pos.le (Law.nonneg _ _); exact le_rfl]
  norm := by
    rw [Fintype.sum_option]
    by_cases hi : i ∈ s.waiting
    · simp only [hi,↓reduceDIte,↓reduceIte,← Finset.mul_sum,Law.norm]
      ring
    simp [hi]

omit [Fintype I] in
theorem active_prob (i : I) :
    (h.law i).prob (fun a => a ≠ none) = if i ∈ s.waiting then p else 0 := by
  rw [Law.prob_sum,Fintype.sum_option]
  by_cases hi : i ∈ s.waiting <;> simp [law,hi,← Finset.mul_sum,Law.norm]

omit [Fintype I] in
theorem bound (i : I) (a : Ω i) :
    (h.law i).mass (some a) ≤ 2*p*s.weight i a := by
  have hp := h.pos
  by_cases hi : i ∈ s.waiting
  · simpa only [law,hi,↓reduceDIte,mul_left_comm p (2:ℝ),mul_assoc] using
      mul_le_mul_of_nonneg_left (h.ample.mass ⟨i,hi⟩ a) hp.le
  simp [law,hi,s.gone i hi]

omit [Fintype I] in
theorem support {a : Ω i} (ha : (h.law i).mass (some a) ≠ 0) :
    i ∈ s.waiting ∧ 0 < D.eligible s i a := by
  by_cases hi : i ∈ s.waiting
  · refine ⟨hi,lt_of_le_of_ne (eligible_le D s i a).1 ?_⟩
    intro he
    simp [law,hi,Ample.law,← he] at ha
  simp [law,hi] at ha

theorem atom {x : ∀ i, Option (Ω i)} (hx : (independent h.law).mass x ≠ 0) (i : I) :
    (h.law i).mass (x i) ≠ 0 := fun he => hx (prod_eq_zero (mem_univ i) he)

theorem eligible {x : ∀ i, Option (Ω i)} (hx : (independent h.law).mass x ≠ 0)
    {f : ∀ i, Ω i} (hf : ∀ i ∈ active x, x i = some (f i)) (hi : i ∈ active x) :
    i ∈ s.waiting ∧ 0 < D.eligible s i (f i) := by
  apply h.support
  rw [← hf _ hi]
  exact h.atom hx _

end Trial

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem no_offer (D : Lists I V Ω) (i : I) : D.offered i none = ∅ := rfl

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem names [∀ i, Nonempty (Ω i)] (x : ∀ i, Option (Ω i)) :
    ∃ f : ∀ i, Ω i, ∀ i ∈ active x, x i = some (f i) := by
  refine ⟨fun i => (x i).getD (Classical.arbitrary _),fun i hi => ?_⟩
  have hn := (mem_filter.mp hi).2
  cases he : x i
  · exact (hn he).elim
  simp [he]

end Lists

end LinearCycles.ListChoice
end
