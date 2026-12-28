module

public import LinearCycles.GuardEndpoints

/-! Count a list once per coordinate that reserves an end site in its designated set. The contribution at the start uses only the total probability of reserving these sites. -/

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

def endTerms : Collection E I (ν × ι) D K c₀ M where
  slots z := F.slots z.1
  weights z := F.weights z.1
  observable z x := if E.hit (S z.1) z.2 (x z.2) then 1 else 0
  coords z := {z.2}
  localize := by
    intro z x y he
    dsimp only
    rw [he z.2 (mem_singleton_self _)]
  nonneg := by intro z x; split <;> norm_num
  domain := F.domain
  inside z := F.inside z.1
  windows z := F.windows z.1
  width := F.width
  positive := F.positive
  charge := F.charge

theorem end_mean (z : ν) (i : ι) (_x : ∀ i, Ω i) :
    (independent P).mean ((F.endTerms S).observable (z,i)) = q P (E.hit (S z)) i := by
  have hd : Depends (insert i ∅) ((F.endTerms S).observable (z,i)) :=
    (F.endTerms S).localize (z,i)
  have hh := restrict_mean P ∅ i (notMem_empty _) _x _ hd
  rw [reveal_empty] at hh
  refine hh.trans ?_
  apply Law.congr
  intro a _
  simp only [endTerms,Function.update_self]

variable [Fintype ν]

theorem end_initial (hd : δ ≤ 1/10) (hs : ∀ z, (S z).card ≤ n) (A : Finset (I × V))
    (J : ℕ → ι) (x : ∀ i, Ω i) :
    ((F.endTerms S).tests A).total J 0 x ≤
      (M^A.card * ∑ z, (F.weights z).value A) * (2*((n:ℝ)*ρ)) := by
  rw [Tests.total,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun z _ => ?_
  have he (i : ι) (_ : i ∈ univ) :
      ((F.endTerms S).tests A).term J (z,i) 0 x ≤
      M^A.card * (F.weights z).value A * (2*q P (E.hit (S z)) i) := by
    have hh := (F.endTerms S).start (z := (z,i)) hd (by simp [endTerms]) A J x
    rw [F.end_mean S z i x] at hh
    exact hh
  refine (sum_le_sum he).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((E.budget _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs _)) E.positive))
    (by norm_num)) (mul_nonneg (pow_nonneg F.positive.le _) ((F.weights z).nonneg _))

end Collection

end LinearCycles.Guards
end
