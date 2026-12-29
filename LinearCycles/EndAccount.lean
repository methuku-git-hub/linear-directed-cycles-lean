module

public import LinearCycles.EndContacts

/-! Stop increasing a target's account once it reaches one half of a percent. Test proposals against the old accounts. -/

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
variable {η : ℝ} {F : ∀ i, Option (Ω i) → Prop}
    {x : ∀ i, Option (Ω i)} {C : Finset I}
variable {τ : I → ℝ} {f : ∀ i, Ω i} (ht : D.Pins T N)

def locked (s : State I V Ω) (τ : I → ℝ) (i : I) :=
  i ∈ s.waiting ∧ (1:ℝ)/200 ≤ τ i

def adding (s : State I V Ω) (τ : I → ℝ) (i : I) :=
  i ∈ s.waiting ∧ τ i < (1:ℝ)/200

def forbidden (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (δ : ℝ)
    (τ : I → ℝ) (l : I) (a : Option (Ω l)) :=
  ∃ i, locked s τ i ∧ 0 < D.endPay T δ i l a

def debit (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (i : I) (x : ∀ i, Option (Ω i)) :=
  ∑ l, D.endPay T δ i l (x l)

def increment (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (δ : ℝ)
    (τ : I → ℝ) (N : ℕ) (x : ∀ i, Option (Ω i)) (i : I) :=
  if adding s τ i then min (D.debit T δ i x) (allowance N) else 0

def update (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (δ : ℝ)
    (τ : I → ℝ) (N : ℕ) (x : ∀ i, Option (Ω i)) (i : I) :=
  τ i + D.increment s T δ τ N x i

def Protected (T : I → V → ℝ) (p : ℝ) (N k : ℕ) (s : State I V Ω) (τ : I → ℝ) :=
  (∀ i, τ i ≤ 1/200 + allowance N) ∧
    ∀ i ∈ s.waiting, contactCost T s.past i ≤ τ i + k * (p*fineRate N)

omit [Fintype V] [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem start_protected (T : I → V → ℝ) (p : ℝ) (N : ℕ) (he : s.past = ∅) :
    Protected T p N 0 s (fun _ => 0) := by
  refine ⟨fun i => by unfold allowance; positivity,fun i _ => ?_⟩
  simp [contactCost,he]

include ht in
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem increment_range (s : State I V Ω) (τ : I → ℝ) (δ : ℝ) (x : ∀ i, Option (Ω i)) (i : I) :
    0 ≤ D.increment s T δ τ N x i ∧ D.increment s T δ τ N x i ≤ allowance N ∧
      D.increment s T δ τ N x i ≤ D.debit T δ i x := by
  have hd : 0 ≤ D.debit T δ i x := sum_nonneg fun _ _ => ht.bill_nn _ _ _ _
  have hn : 0 ≤ allowance N := by unfold allowance; positivity
  unfold increment
  split
  · exact ⟨le_min hd hn,min_le_right _ _,min_le_left _ _⟩
  exact ⟨le_rfl,hn,hd⟩

include ht in
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem Protected.ceiling (ha : Protected T p N k s τ) (δ : ℝ) (x : ∀ i, Option (Ω i)) (i : I) :
    D.update s T δ τ N x i ≤ 1/200 + allowance N := by
  unfold update
  by_cases he : adding s τ i
  · exact add_le_add he.2.le (increment_range ht s τ δ x i).2.1
  simp only [increment,he,↓reduceIte,add_zero]
  exact ha.1 i

include ht in
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem accepted_debit (hN : ChargeScale N) (hs : D.Short N)
    (hc : D.Survivors T δ (heavyCut N) (D.forbidden s T δ τ) x C)
    (hi : i ∈ s.waiting) (hh : within (D.light T δ (heavyCut N) i) (allowance N/2) x) :
    ∑ l ∈ C, D.endPay T δ i l (x l) ≤ D.increment s T δ τ N x i := by
  unfold increment
  split
  · exact hc.end_budget ht hN hs i hh
  next he =>
    have hf : locked s τ i := ⟨hi,le_of_not_gt fun hg => he ⟨hi,hg⟩⟩
    exact sum_nonpos fun l hl => le_of_not_gt fun hg => hc.allowed _ hl ⟨i,hf,hg⟩

end Lists

end LinearCycles.ListChoice
end
