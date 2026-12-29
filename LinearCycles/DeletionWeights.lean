module

public import LinearCycles.DeletionRates

/-! Family masks and column weights. Decreasing all weights and prices at fixed interaction parameters reduces the capacities. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem family_nn (hw : ∀ q, 0 ≤ W q) (i : I) (q : Item Ω) : 0 ≤ family W i q := by
  unfold family
  split <;> [exact hw q;exact le_rfl]

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem weight_nn (hw : ∀ q, 0 ≤ W q) (hΓ : ∀ j, 1 ≤ Γ j)
    (i : I) (c : Item Ω ⊕ Item Ω) : 0 ≤ weight Γ W i c := by
  cases c with
  | inl q => exact family_nn hw i q
  | inr q => exact mul_nonneg (zero_le_one.trans (hΓ _)) (hw q)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem signal_nn (hY : ∀ j, 0 ≤ Y j) (D : Lists I V Ω) (q : Item Ω) :
    0 ≤ signalPrice D Y q := by
  refine sum_nonneg fun j _ => ?_
  split <;> [exact hY _;exact le_rfl]

omit [DecidableEq I] in
theorem prices_nn (hY : ∀ j, 0 ≤ Y j) (L : Limits I V) (S : Scheme V) (D : Lists I V Ω)
    (B : Board V) (W : Item Ω → ℝ) (q : Item Ω) : 0 ≤ L.prices S D B Y W q :=
  add_nonneg (price_nn _ _ _ _ _ _) (signal_nn hY _ _)

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem valid (hΓ : ∀ j, 1 ≤ Γ j) (hp : ∀ q, 0 ≤ P q) (hw : ∀ q, 0 ≤ W q)
    (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (ρ₀ : ℝ) (i : I) :
    (L.charges S D Γ ρ₀ P W i).Valid := by
  refine ⟨family_nn hw i,hp,weight_nn hw hΓ i,?_,fun q c =>
    mul_nonneg (L.coefficient_nn _ _ _ _ _) (exp_pos _).le⟩
  rintro (q|q)
  · exact zero_le_one
  exact L.nonneg

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem family_mono (h : ∀ q, W' q ≤ W q) (i : I) (q : Item Ω) :
    family W' i q ≤ family W i q := by
  unfold family
  split <;> [exact h q;exact le_rfl]

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem reduced (hΓ : ∀ j, 1 ≤ Γ j) (hp : ∀ q, 0 ≤ P' q) (hw : ∀ q, 0 ≤ W' q)
    (hp' : ∀ q, P' q ≤ P q) (hw' : ∀ q, W' q ≤ W q)
    (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (ρ₀ : ℝ) (i : I) :
    (L.charges S D Γ ρ₀ P W i).Reduced (L.charges S D Γ ρ₀ P' W' i) := by
  refine ⟨valid hΓ (fun q => (hp q).trans (hp' q)) (fun q => (hw q).trans (hw' q)) _ _ _ _ _,
    valid hΓ hp hw _ _ _ _ _,family_mono hw' i,hp',?_,rfl,rfl⟩
  rintro (q|q)
  · exact family_mono hw' i _
  exact mul_le_mul_of_nonneg_left (hw' _) (zero_le_one.trans (hΓ _))

theorem family_sum (W : Item Ω → ℝ) (i : I) :
    (∑ q, family W i q) = ∑ a, W ⟨i,a⟩ := by
  rw [Fintype.sum_sigma,sum_eq_single_of_mem i (mem_univ _)]
  · simp [family]
  exact fun j _ hj => by simp [family,hj]

theorem mass (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (Γ : I → ℝ)
    (ρ₀ : ℝ) (P : Item Ω → ℝ) (s : State I V Ω) (i : I) :
    (L.charges S D Γ ρ₀ P s.item i).net.mass = rawAmount s i := family_sum _ _

end Limits

end LinearCycles.ListChoice
end
