module

public import LinearCycles.TrialSites

/-! Charges for end contacts and for weak sites reached by the outside of another list. A site contributes to at most one of the two. -/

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
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}

def bill (D : Lists I V Ω) (T : I → V → ℝ) (i : I) (H : I → V → Prop)
    (l : I) (a : Option (Ω l)) := ∑ v ∈ D.offered l a, if H l v then T i v else 0

def high (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i l : I) (v : V) :=
  l ≠ i ∧ v ∈ D.ends l ∧ δ ≤ T i v

def low (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i l : I) (v : V) :=
  l ≠ i ∧ v ∈ D.ends l ∧ T i v < δ

def weakHit (D : Lists I V Ω) (i l : I) (v : V) :=
  v ∉ D.ends l ∧ ¬ D.strong i v

def endPay (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i : I) :=
  D.bill T i (D.high T δ i)

def tinyPay (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i : I) :=
  D.bill T i (D.low T δ i)

def weakPay (D : Lists I V Ω) (T : I → V → ℝ) (i : I) :=
  D.bill T i (D.weakHit i)

def charge (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i : I) :=
  D.bill T i (fun l v => D.high T δ i l v ∨ D.weakHit i l v)

omit [Fintype V] [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem charge_split (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i l : I) (a : Option (Ω l)) :
    D.charge T δ i l a = D.endPay T δ i l a + D.weakPay T i l a := by
  unfold charge endPay weakPay bill
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ D.ends l <;> simp [high,weakHit,hv]

omit [Fintype V] [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem no_self (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i : I) (a : Option (Ω i)) :
    D.charge T δ i i a = 0 := by
  refine sum_eq_zero fun v _ => ite_eq_right ?_
  rintro (⟨hn,_⟩|⟨hv,hs⟩)
  · exact hn rfl
  exact hs (D.covers i v hv)

namespace Pins
variable (ht : D.Pins T N)
include ht

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem bill_nn (i : I) (H : I → V → Prop) (l : I) (a : Option (Ω l)) :
    0 ≤ D.bill T i H l a := by
  refine sum_nonneg fun v _ => ?_
  split <;> [exact ht.nn i v; exact le_rfl]

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem per_target (hs : D.Short N) (i : I) (H : I → V → Prop) (l : I) (a : Option (Ω l)) :
    D.bill T i H l a ≤ endCount N * pinPeak N := by
  cases a
  · simp [bill,offered,pinPeak,endCount]; positivity
  next q =>
    rw [bill,offered]
    refine le_trans (b := ∑ v ∈ D.sites l q, if v ∈ D.ends i then pinPeak N else 0)
      (sum_le_sum fun v _ => ?_) ?_
    · by_cases hv : v ∈ D.ends i
      · rw [ite_eq_left hv]
        split <;> [exact ht.peak _ _; exact (ht.nn i v).trans (ht.peak i v)]
      simp [hv,ht.outside _ _ hv]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hs.ends i l q) (by unfold pinPeak; positivity)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem per_source (δ : ℝ) (l : I) (a : Option (Ω l)) :
    ∑ i, D.charge T δ i l a ≤ ((D.offered l a).card : ℝ) * pinCap N := by
  unfold charge bill
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v _ => le_trans (sum_le_sum fun i _ => ?_) (ht.column v)
  split <;> [exact le_rfl; exact ht.nn i v]

end Pins
end Lists

end LinearCycles.ListChoice
end
