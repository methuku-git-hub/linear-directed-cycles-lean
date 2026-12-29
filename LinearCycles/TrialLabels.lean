module

public import LinearCycles.TrialBills

/-! A proposal is labelled by its visited sites and each target to which it gives a large charge. -/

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

def heavy (D : Lists I V Ω) (T : I → V → ℝ) (δ η : ℝ) (l : I) (a : Option (Ω l)) :=
  univ.filter fun i => η ≤ D.charge T δ i l a

def labels (D : Lists I V Ω) (T : I → V → ℝ) (δ η : ℝ) (l : I) (a : Option (Ω l)) :=
  (D.offered l a).disjSum (D.heavy T δ η l a)

def light (D : Lists I V Ω) (T : I → V → ℝ) (δ η : ℝ) (i l : I) (a : Option (Ω l)) :=
  if D.charge T δ i l a < η then D.charge T δ i l a else 0

def clashes (D : Lists I V Ω) (T : I → V → ℝ) (δ η : ℝ) (F : ∀ i, Option (Ω i) → Prop) :=
  Rejection.edge F (D.labels T δ η)

omit [Fintype V] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem mem_label : Sum.inr i ∈ D.labels T δ η l a ↔ η ≤ D.charge T δ i l a := by
  simp [labels,heavy]

omit [Fintype V] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem labels_none (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (he : 0 < η) (l : I) :
    D.labels T δ η l none = ∅ := by
  ext z
  cases z <;> simp [labels,heavy,charge,bill,offered,he.not_ge]

namespace Pins
variable (ht : D.Pins T N)
include ht

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem labels_card (hs : D.Short N) (δ : ℝ) (he : 0 < η) (l : I) (a : Ω l) :
    ((D.labels T δ η l (some a)).card : ℝ) ≤ (N:ℝ)^2 + (N:ℝ)^2*pinCap N/η := by
  rw [labels,card_disjSum,Nat.cast_add,offered]
  refine add_le_add (hs.length l a) ((le_div_iff₀ he).mpr ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.length l a) (by unfold pinCap; positivity))
  refine le_trans ?_ (ht.per_source δ l (some a))
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ hi => (mem_filter.mp hi).2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ht.bill_nn _ _ _ _)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem light_range (he : 0 < η) (δ : ℝ) (i l : I) (a : Option (Ω l)) :
    0 ≤ D.light T δ η i l a ∧ D.light T δ η i l a ≤ η ∧
      D.light T δ η i l a ≤ D.charge T δ i l a := by
  unfold light
  split
  next hh => exact ⟨ht.bill_nn _ _ _ _,hh.le,le_rfl⟩
  exact ⟨le_rfl,he.le,ht.bill_nn _ _ _ _⟩

end Pins

namespace Trial
variable (h : D.Trial s p) (ht : D.Pins T N)
include ht

theorem target_load (hs : D.Capped s T) (hp : h.Sparse) (δ : ℝ) (he : 0 < η) (i : I) :
    Rejection.labelLoad h.law (D.labels T δ η) (.inr i) ≤
      (2*p*pinCap N+p)*endCount N / η := by
  rw [le_div_iff₀ he,Rejection.labelLoad,Finset.sum_mul]
  refine le_trans (sum_le_sum fun l _ => ?_) (h.full_mean ht hs hp δ i)
  rw [Law.prob,← Law.scale_right]
  refine Law.mono _ fun a => ?_
  split
  next ha => rw [one_mul]; exact mem_label.mp ha
  rw [zero_mul]
  exact ht.bill_nn _ _ _ _

theorem load_bound (hs : D.Capped s T) (hp : h.Sparse) (δ : ℝ) (he : 0 < η)
    (h₁ : p ≤ μ) (h₂ : (2*p*pinCap N+p)*endCount N / η ≤ μ) (z : V ⊕ I) :
    Rejection.labelLoad h.law (D.labels T δ η) z ≤ μ := by
  cases z
  next v =>
    refine le_trans ?_ ((hp v).trans h₁)
    refine sum_le_sum fun l _ => le_of_eq (Law.congr _ fun a _ => ?_)
    by_cases hv : v ∈ D.offered l a <;> simp [labels,hv]
  next i => exact (h.target_load ht hs hp δ he i).trans h₂

end Trial
end Lists

end LinearCycles.ListChoice
end
