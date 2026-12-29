module

public import LinearCycles.TrialLabels

/-! The remaining active proposals avoid every forbidden value. They use disjoint sites and at most one heavy charge per target. -/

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
open Rejection

structure Survivors (D : Lists I V Ω) (T : I → V → ℝ) (δ η : ℝ)
    (F : ∀ i, Option (Ω i) → Prop) (x : ∀ i, Option (Ω i)) (C : Finset I) : Prop where
  active : C ⊆ Lists.active x
  allowed : ∀ i ∈ C, ¬ F i (x i)
  separate : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (D.labels T δ η i (x i)) (D.labels T δ η j (x j))

omit [Fintype V] [∀ i, Fintype (Ω i)] in
theorem survivors (D : Lists I V Ω) (T : I → V → ℝ) (δ η : ℝ)
    (F : ∀ i, Option (Ω i) → Prop) (x : ∀ i, Option (Ω i)) :
    ∃ H, Matching (fun e => D.clashes T δ η F e x) H ∧
      D.Survivors T δ η F x (active x \ covered H) := by
  obtain ⟨H,hh,hc⟩ := maximal fun e => D.clashes T δ η F e x
  refine ⟨H,hh,sdiff_subset,?_,?_⟩
  · intro i hi hf
    have he : D.clashes T δ η F (i,i) x := by simp [clashes,edge,hf]
    exact (mem_sdiff.mp hi).2 (or_self_iff.mp (hc _ _ he))
  intro i hi j hj hij
  by_contra hn
  have he : D.clashes T δ η F (i,j) x := by simp [clashes,edge,hij,hn]
  exact (hc _ _ he).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2

namespace Survivors
variable (hc : D.Survivors T δ η F x C)
include hc

omit [Fintype V] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem apart (hi : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) :
    Disjoint (D.offered i (x i)) (D.offered j (x j)) :=
  disjoint_left.mpr fun _ hv hz => disjoint_left.mp (hc.separate i hi j hj hne)
    (inl_mem_disjSum.mpr hv) (inl_mem_disjSum.mpr hz)

omit [Fintype V] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem unique (i : I) :
    (C.filter fun l => η ≤ D.charge T δ i l (x l)).card ≤ 1 := by
  refine card_le_one.mpr fun j hj k hk => ?_
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  by_contra hn
  exact disjoint_left.mp (hc.separate _ hj _ hk hn) (mem_label.mpr hj') (mem_label.mpr hk')

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem charges (ht : D.Pins T N) (hs : D.Short N) (he : 0 < η) (i : I)
    (hh : within (D.light T δ η i) b x) :
    ∑ l ∈ C, D.charge T δ i l (x l) ≤ endCount N * pinPeak N + b := by
  let U := C.filter fun l => η ≤ D.charge T δ i l (x l)
  have hu : ∑ l ∈ U, D.charge T δ i l (x l) ≤ endCount N * pinPeak N := by
    refine (sum_le_sum fun l (_ : l ∈ U) =>
      ht.per_target hs i (fun j v => D.high T δ i j v ∨ D.weakHit i j v) l (x l)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (by unfold endCount pinPeak; positivity)
      (by exact_mod_cast hc.unique i)
  have hl : ∑ l ∈ C, D.light T δ η i l (x l) ≤ b :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ =>
      (ht.light_range he δ i l (x l)).1).trans hh
  refine le_trans ?_ (add_le_add hu hl)
  unfold U
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  by_cases hh : η ≤ D.charge T δ i l (x l)
  · simp [light,hh,not_lt.mpr hh]
  simp [light,hh,lt_of_not_ge hh]

end Survivors
end Lists

end LinearCycles.ListChoice
end
