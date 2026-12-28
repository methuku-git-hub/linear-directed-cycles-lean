module

public import LinearCycles.GuardSet

/-! A window omitting at most K sites incurs an exponential cost controlled by the per-site reservation probabilities, independently of the disclosure order. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {X : Finset V} {w w' : ℝ} {f : (∀ i, Ω i) → ℝ}
namespace Experiment
variable (E : Experiment P V ρ δ N)

omit [DecidableEq ι] in
theorem q_diff (h : ∀ v ∈ Y, v ∈ Z ∨ v ∈ X) (i : ι) :
    q P (E.hit Y) i - q P (E.hit Z) i ≤ q P (E.hit X) i := by
  rw [sub_le_iff_le_add,add_comm]
  refine le_trans ?_ ((P i).prob_union (E.hit Z i) (E.hit X i))
  refine Law.mono _ fun a => ?_
  have he : E.hit Y i a → E.hit Z i a ∨ E.hit X i a := by
    rintro ⟨v,hv,ha⟩
    exact (h v hv).imp (fun hz => ⟨v,hz,ha⟩) (fun hx => ⟨v,hx,ha⟩)
  by_cases hh : E.hit Y i a
  · simp [hh,he hh]
  simp only [ite_eq_right hh]
  split <;> norm_num

omit [DecidableEq ι] in
theorem window_cost (h : ∀ v ∈ Y, v ∈ Z ∨ v ∈ X) (hk : X.card ≤ K) (S : Finset ι) :
    ∑ i ∈ S, (q P (E.hit Y) i - q P (E.hit Z) i) ≤ (K:ℝ)*ρ :=
  (sum_le_sum fun i _ => E.q_diff h i).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => q_nonneg _ _ _).trans
      ((E.budget X).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) E.positive)))

theorem window (h : ∀ v ∈ Y, v ∈ Z ∨ v ∈ X) (hk : X.card ≤ K) (hs : Z ⊆ Y)
    (hw : 0 ≤ w) (S : Finset ι) (x : ∀ i, Ω i) :
    weight P (E.hit Y) w S x ≤ exp (2 * (K:ℝ)*ρ) * weight P (E.hit Z) w S x := by
  have he (i a) : E.hit Z i a → E.hit Y i a := by
    rintro ⟨v,hv,ha⟩
    exact ⟨v,hs hv,ha⟩
  rw [mul_assoc (2:ℝ)]
  exact (window_weight P _ _ he (E.half Y) hw S x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (E.window_cost h hk S) (by norm_num)))
    (weight_nonneg _ _ _ _ _ hw))

theorem compare (h : ∀ v ∈ Y, v ∈ Z ∨ v ∈ X) (hk : X.card ≤ K) (hs : Z ⊆ Y)
    (hw : 0 ≤ w) (hf : ∀ x, 0 ≤ f x)
    (hM : 0 ≤ M) (he : M*w ≤ b*w') (S : Finset ι) (x : ∀ i, Ω i) :
    M * test P (E.hit Y) w f S x ≤ b * exp (2 * (K:ℝ)*ρ) * test P (E.hit Z) w' f S x := by
  rw [test,test,← Law.scale,← Law.scale]
  refine Law.mono _ fun z => ?_
  rw [← mul_assoc,← mul_assoc (b * _)]
  apply mul_le_mul_of_nonneg_right _ (hf z)
  have hu := mul_le_mul_of_nonneg_left (E.window h hk hs hw univ z) hM
  refine hu.trans ?_
  unfold weight
  have hp := prod_nonneg (s := univ) fun i _ => factor_nonneg P (E.hit Z) i (z i)
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg (exp_pos (2 * (K:ℝ)*ρ)).le hp)]

end Experiment

end LinearCycles.Guards
end
