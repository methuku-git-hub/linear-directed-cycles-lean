module

public import LinearCycles.GuardEndpoints
public import LinearCycles.JointJump

/-! A uniform bound on the terms involving the newly exposed coordinate also controls their old sum by the martingale identity. Thus we can bound both sides by testing new outcomes alone. -/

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
variable (F : Collection E I ν D K c₀ M)

theorem known (hk : F.coords z ⊆ past J j) (x : ∀ i, Ω i) :
    (F.tests A).term J z j x = M^A.card * (F.weights z).adjusted E (past J j) x A *
      F.observable z x := by
  rw [Tests.term,exposure_id _ _ ((F.tests A).hit z),F.weight_eq]
  exact congrArg (_ * ·) (reveal_known _ _ _ (F.localize z) hk)

omit [DecidableEq ι] in
theorem factor_two (Y : Finset V) (i : ι) (a : Ω i) : factor P (E.hit Y) i a ≤ 2 := by
  unfold factor
  split
  · norm_num
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (E.safe Y i))]
  linarith only [E.half Y i]

theorem known_update (hk : F.coords z ⊆ past J (j+1)) (hj : J j ∉ past J j)
    (x : ∀ i, Ω i) (a : Ω (J j)) :
    (F.tests A).term J z (j+1) (Function.update x (J j) a) ≤
      2 * (M^A.card * (F.weights z).adjusted E (past J j) x A) *
        F.observable z (Function.update x (J j) a) := by
  rw [F.known hk,past_succ,Prices.adjusted,weight_insert _ _ _ _ _ _ hj]
  refine mul_le_mul_of_nonneg_right ?_ (F.nonneg _ _)
  rw [← mul_assoc,mul_comm _ (factor _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (factor_two _ _ _)
    (mul_nonneg (pow_nonneg F.positive.le _) ((F.weights z).adjusted_nn _ _ _ _))

variable [Fintype ν]

theorem affected_change (hj : J j ∉ past J j)
    (h : ∀ a, ∑ z ∈ F.affected (J j), (F.tests A).term J z (j+1) (Function.update x (J j) a) ≤ b)
    (a : Ω (J j)) : ∑ z ∈ F.affected (J j), F.change A J j x a z ≤ 2*b := by
  have hold := ((P (J j)).mono (g := fun _ => b) h).trans_eq (mean_const _ _)
  rw [Law.sum] at hold
  have eq (z : ν) : (F.tests A).term J z j x =
      (P (J j)).mean (fun a => (F.tests A).term J z (j+1) (Function.update x (J j) a)) := by
    rw [Tests.term]
    simp only [Tests.term,past_succ]
    exact (test_martingale P _ _ _ _ _ _ hj).symm
  have hbefore : ∑ z ∈ F.affected (J j), (F.tests A).term J z j x ≤ b :=
    le_trans (le_of_eq (sum_congr rfl (fun z _ => eq z))) hold
  have he (z) (_ : z ∈ F.affected (J j)) : F.change A J j x a z ≤
      (F.tests A).term J z (j+1) (Function.update x (J j) a) + (F.tests A).term J z j x := by
    unfold change
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ((F.tests A).nonneg _ _ _ _),
      abs_of_nonneg ((F.tests A).nonneg _ _ _ _)])
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,two_mul]
  exact add_le_add (h a) hbefore

end Collection

end LinearCycles.Guards
end
