module

public import LinearCycles.EndTerms
public import LinearCycles.AffectedTerms

/-! Revealing one coordinate determines its entire contribution to the end-loss test. Each successful list gains at most a factor two in this step. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {A B : Finset (I × V)} {a c : I} {v : V} {m : I × V} {z : ν}
variable {J : ℕ → ι} {x : ∀ i, Ω i}
variable {c₀ : ℝ} {Q : Slots I V} {E : Experiment P V ρ δ N}
namespace Collection
variable (F : Collection E I ν D K c₀ M) (S : ν → Finset V)
variable [Fintype ν]

theorem end_sum (i : ι) (g : ν × ι → ℝ) :
    ∑ z ∈ (F.endTerms S).affected i, g z = ∑ z, g (z,i) := by
  rw [affected,sum_filter,Fintype.sum_prod_type]
  simp [endTerms]

theorem end_post (hj : J j ∉ past J j) (A : Finset (I × V))
    (x : ∀ i, Ω i) (a : Ω (J j)) :
    ∑ z ∈ (F.endTerms S).affected (J j),
      ((F.endTerms S).tests A).term J z (j+1) (Function.update x (J j) a) ≤
      2 * ∑ z, if E.hit (S z) (J j) a then M^A.card * (F.weights z).adjusted E (past J j) x A else 0 := by
  rw [F.end_sum,Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hsub : (F.endTerms S).coords (z,J j) ⊆ past J (j+1) := by
    rw [past_succ]
    exact singleton_subset_iff.mpr (mem_insert_self _ _)
  refine ((F.endTerms S).known_update hsub hj x a).trans_eq ?_
  simp only [endTerms,Function.update_self,mul_ite,mul_zero,mul_one]

end Collection

end LinearCycles.Guards
end
