module

public import LinearCycles.EndDisclosure

/-! Bound the effect of a disclosure by summing the individual tests through the sites reserved in that outcome. The old terms are covered by averaging the new ones. -/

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

omit [DecidableEq ι] in
theorem sum_hits (f : ν → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hb : 0 ≤ b) (hs : ∀ v, (∑ z, if v ∈ S z then f z else 0) ≤ b) (i : ι) (a : Ω i) :
    (∑ z, if E.hit (S z) i a then f z else 0) ≤ (N:ℝ)*b := by
  have hh (z : ν) : (if E.hit (S z) i a then f z else 0) ≤
      ∑ v ∈ E.reserve i a, if v ∈ S z then f z else 0 := by
    have hn (v) (_ : v ∈ E.reserve i a) : 0 ≤ (if v ∈ S z then f z else 0) := by
      split <;> [exact hf z; exact le_rfl]
    split
    next h =>
      obtain ⟨v,hv,ha⟩ := h
      refine le_trans ?_ (single_le_sum hn ha)
      rw [ite_eq_left hv]
    exact sum_nonneg hn
  refine (sum_le_sum fun z _ => hh z).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun v _ => hs v).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (E.size i a)) hb

theorem end_jump (hj : J j ∉ past J j) (hb : 0 ≤ b)
    (hs : ∀ v, (∑ z, if v ∈ S z then M^A.card * (F.weights z).adjusted E (past J j) x A else 0) ≤ b)
    (a : Ω (J j)) :
    ∑ z ∈ (F.endTerms S).affected (J j), (F.endTerms S).change A J j x a z ≤ 4*N*b := by
  rw [show 4*(N:ℝ)*b = 2*(2*((N:ℝ)*b)) by ring]
  refine (F.endTerms S).affected_change hj (fun a => (F.end_post S hj A x a).trans ?_) a
  exact mul_le_mul_of_nonneg_left (sum_hits S _ (fun z => mul_nonneg (pow_nonneg F.positive.le _)
    ((F.weights z).adjusted_nn _ _ _ _)) hb hs (J j) a) (by norm_num)

end Collection

end LinearCycles.Guards
end
