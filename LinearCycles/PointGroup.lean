module

public import LinearCycles.PointFamily

/-! Collect many tests at one vertex. Their probabilities are summed only over the indices allowed at that vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}

variable {I : Type} {D T : ℝ}

theorem union_estimate {E : Type} [Fintype E] (p : Law E) (M : Finset I) (A : I → E → Prop)
    (h : ∀ i ∈ M, p.prob (A i) ≤ exp (-T)) (hm : (M.card : ℝ) ≤ exp D) (ht : D + H ≤ T) :
    p.prob (fun x => ∃ i ∈ M, A i x) ≤ exp (-H) := by
  have hu : p.prob (fun x => ∃ i ∈ M, A i x) ≤ ∑ i ∈ M, p.prob (A i) := by
    unfold prob
    rw [← Law.sum]
    apply Law.mono
    intro x
    have hn (i : I) (_ : i ∈ M) : (0:ℝ) ≤ if A i x then 1 else 0 := by split <;> norm_num
    split
    next hh =>
      obtain ⟨i,hi,he⟩ := hh
      exact (ite_eq_left he).symm.trans_le (single_le_sum hn hi)
    exact sum_nonneg hn
  refine hu.trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

variable [Fintype V]

abbrev groupAt (M : V → Finset I) (A : V → I → (∀ i, Ω i) → Prop) :=
  atPoints (fun v x => ∃ i ∈ M v, A v i x)

theorem group_bounds (M : V → Finset I) (A : V → I → (∀ i, Ω i) → Prop)
    (hl : 0 ≤ L) (hv : ∀ v, ((around X (100*r) v).card:ℝ) ≤ exp L)
    (hd : ∀ v, ∀ i ∈ M v, ReadsOn P (region X r o {v}) (A v i))
    (hp : ∀ v, ∀ i ∈ M v, (independent P).prob (A v i) ≤ exp (-T))
    (hm : ∀ v, ((M v).card:ℝ) ≤ exp D) (ht : D + H ≤ T) :
    (groupAt M A).Bounds P X r o (6*L) H := by
  refine point_bounds _ _ hl hv ?_ (fun v => union_estimate _ _ _ (hp v) (hm v) ht)
  intro v x y hx hy he
  exact exists_congr fun i => and_congr_right fun hi => hd v i hi x y hx hy he

end LinearCycles.Law
end
