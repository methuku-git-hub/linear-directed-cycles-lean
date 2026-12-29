module

public import LinearCycles.WaitingLaw

/-! Switch to a law on the waiting families. Normalization costs a factor of at most two, including at strong sites. -/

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

structure Short (D : Lists I V Ω) (N : ℕ) : Prop where
  length : ∀ i a, ((D.sites i a).card:ℝ) ≤ (N:ℝ)^2
  ends : ∀ i j q, (((D.sites j q).filter (· ∈ D.ends i)).card:ℝ) ≤ endCount N

structure Terminal (D : Lists I V Ω) (s : State I V Ω) (N : ℕ) : Prop where
  short : D.Short N
  ample : D.Ample s
  peak : ∀ i ∈ s.waiting, ∀ v, 2 * D.site s i v ≤ ListChoice.peak N
  bulk : ∀ i ∈ s.waiting, ∀ v ∉ D.ends i, 2 * D.site s i v ≤ bulkPeak N
  total : ∀ v, 2 * (∑ i ∈ s.waiting, D.site s i v) ≤ totalPeak N
  strong : ∀ v, 2 * D.throughStrong s v ≤ strongPeak N

variable (h : D.Terminal s N)

omit [Fintype I] [DecidableEq I] in
theorem Terminal.last : (D.remaining s).Last h.ample.law N := by
  refine ⟨fun i => h.short.length i.val,fun i j => h.short.ends i.val j.val,
    fun i v => (h.ample.hit_bound _ _).trans (h.peak _ i.property v),
    fun i v hv => (h.ample.hit_bound _ _).trans (h.bulk _ i.property v hv),?_,?_⟩
  · intro v
    refine le_trans (sum_le_sum fun i _ => h.ample.hit_bound i v) (le_trans ?_ (h.total v))
    rw [← Finset.mul_sum]
    exact le_of_eq (congrArg (2 * ·) (sum_attach s.waiting (fun i => D.site s i v)))
  intro v
  refine le_trans ?_ (h.strong v)
  rw [strongTotal,sum_filter,throughStrong,← sum_attach s.waiting (fun i =>
    if D.strong i v then D.site s i v else 0),Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : D.strong i.val v
  · simpa only [remaining,hi,↓reduceIte] using h.ample.hit_bound i v
  simp [remaining,hi]

include h in
omit [Fintype I] [DecidableEq I] in
theorem Terminal.solve [∀ i, Nonempty (Ω i)] (hs : FinalScale N) : D.solution s := by
  obtain ⟨f,hf,hd⟩ := h.last.choose hs
  let g := fun i => if hi : i ∈ s.waiting then f ⟨i,hi⟩ else Classical.arbitrary (Ω i)
  have he (i : I) (hi : i ∈ s.waiting) : g i = f ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨g,?_,?_⟩
  · intro i hi
    rw [he i hi]
    have hh : D.eligible s i (f ⟨i,hi⟩) / D.amount s i ≠ 0 := hf ⟨i,hi⟩
    exact lt_of_le_of_ne (eligible_le _ _ _ _).1 (div_ne_zero_iff.mp hh).1.symm
  intro i hi j hj hij
  rw [he i hi,he j hj]
  exact hd ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hij (congrArg Subtype.val he))

end Lists

end LinearCycles.ListChoice
end
