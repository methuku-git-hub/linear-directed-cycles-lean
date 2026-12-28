module

public import LinearCycles.HitMass

/-! A single reservation experiment. Each coordinate produces a finite set of sites, possibly the empty set. The two probability budgets control arbitrary tested sets. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

structure Experiment (P : ∀ i, Law (Ω i)) (V : Type) (ρ δ : ℝ) (N : ℕ) where
  reserve : ∀ i, Ω i → Finset V
  size : ∀ i a, (reserve i a).card ≤ N
  site : ∀ v, ∑ i, (P i).prob (fun a => v ∈ reserve i a) ≤ ρ
  rare : ∀ i, (P i).prob (fun a => (reserve i a).Nonempty) ≤ δ
  positive : 0 ≤ ρ
  small : δ ≤ 1/2

namespace Experiment
variable (E : Experiment P V ρ δ N)

def hit (Y : Finset V) (i : ι) (a : Ω i) : Prop := ∃ v ∈ Y, v ∈ E.reserve i a

theorem rate (Y : Finset V) (i : ι) : q P (E.hit Y) i ≤ δ := by
  refine le_trans (Law.mono _ ?_) (E.rare i)
  intro a
  by_cases hh : E.hit Y i a
  · obtain ⟨v,hv₁,hv⟩ := hh
    simp [show E.hit Y i a from ⟨v,hv₁,hv⟩,show (E.reserve i a).Nonempty from ⟨v,hv⟩]
  simp only [ite_eq_right hh]
  split <;> norm_num

theorem half (Y : Finset V) (i : ι) : q P (E.hit Y) i ≤ 1/2 := (E.rate Y i).trans E.small
theorem safe (Y : Finset V) (i : ι) : q P (E.hit Y) i < 1 :=
  lt_of_le_of_lt (E.half Y i) (by norm_num)

theorem bound (Y : Finset V) (i : ι) :
    q P (E.hit Y) i ≤ ∑ v ∈ Y, (P i).prob (fun a => v ∈ E.reserve i a) := by
  unfold q Law.prob
  rw [← Law.sum]
  apply Law.mono
  intro a
  have hn (v : V) (_ : v ∈ Y) : 0 ≤ @ite ℝ (v ∈ E.reserve i a) (Classical.propDecidable _) 1 0 := by
    split <;> norm_num
  split
  next h =>
    obtain ⟨v,hv,he⟩ := h
    refine le_trans ?_ (single_le_sum hn hv)
    simp [he]
  exact sum_nonneg hn

theorem budget (Y : Finset V) : ∑ i, q P (E.hit Y) i ≤ Y.card * ρ := by
  refine (sum_le_sum fun i _ => E.bound Y i).trans ?_
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum fun v (_ : v ∈ Y) => E.site v

end Experiment

end LinearCycles.Guards
end
