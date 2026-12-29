module

public import LinearCycles.DeletionWeights

/-! At fixed signals a decrease of list weights can only decrease every surviving score price. Lists are erased simultaneously in all roles. -/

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
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}

def trim (E : Finset (Item Ω)) (W : Item Ω → ℝ) (q : Item Ω) :=
  if q ∈ E then 0 else W q

def part (E : Finset (Item Ω)) (W : Item Ω → ℝ) (q : Item Ω) :=
  if q ∈ E then W q else 0

section
omit [Fintype I] [∀ i, Fintype (Ω i)]
theorem trim_nn (hw : ∀ q, 0 ≤ W q) (E : Finset (Item Ω)) (q : Item Ω) :
    0 ≤ trim E W q := by unfold trim; split <;> [exact le_rfl;exact hw _]

theorem part_nn (hw : ∀ q, 0 ≤ W q) (E : Finset (Item Ω)) (q : Item Ω) :
    0 ≤ part E W q := by unfold part; split <;> [exact hw _;exact le_rfl]

theorem trim_split (E : Finset (Item Ω)) (W : Item Ω → ℝ) (q : Item Ω) :
    trim E W q + part E W q = W q := by unfold trim part; split <;> simp

theorem trim_le (hw : ∀ q, 0 ≤ W q) (E : Finset (Item Ω)) (q : Item Ω) :
    trim E W q ≤ W q := (le_add_of_nonneg_right (part_nn hw E q)).trans_eq (trim_split E W q)

theorem part_mem (hh : 0 < part E W q) : q ∈ E ∧ 0 < W q := by
  unfold part at hh
  split at hh
  · exact ⟨‹_›,hh⟩
  exact (lt_irrefl _ hh).elim

end

theorem part_sum (E : Finset (Item Ω)) (W : Item Ω → ℝ) :
    (∑ q, part E W q) = ∑ q ∈ E, W q := by
  simp only [part,← sum_filter,filter_mem_eq_inter,univ_inter]

omit [DecidableEq I] in
theorem score_mono (hB : B.Admissible) (hw : ∀ q, 0 ≤ W' q) (hu : ∀ q, W' q ≤ W q)
    (S : Scheme V) (D : Lists I V Ω) (a : V × V) :
    S.score D B W' a ≤ S.score D B W a := by
  have he : S.load D B W' a ≤ S.load D B W a := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun q _ => ?_) (normal_pos hB S a).le
    exact mul_le_mul_of_nonneg_right (hu _) (S.factor_pos _ _ _ _).le
  have hh := Scheme.load_nn hB hw S D a
  exact sub_le_sub (sub_le_sub (log_le_log (by positivity : 0 < 1+S.load D B W' a)
    (add_le_add le_rfl he)) le_rfl) le_rfl

omit [DecidableEq I] in
theorem price_mono (hB : B.Admissible) (hw : ∀ q, 0 ≤ W' q) (hu : ∀ q, W' q ≤ W q)
    (S : Scheme V) (D : Lists I V Ω) (N : ℕ) (q : Item Ω) :
    S.price D B W' N q ≤ S.price D B W N q := by
  refine add_le_add le_rfl (min_le_min le_rfl (sum_le_sum fun a _ => ?_))
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (score_mono hB hw hu S D a) le_rfl) _

structure Fixed (B : Board V) (Γ Y : I → ℝ) (ρ : ℝ) : Prop where
  board : B.Admissible
  premium : ∀ i, 1 ≤ Γ i
  signal : ∀ i, 0 ≤ Y i
  slope : 0 ≤ ρ

theorem Fixed.reduced (h : Fixed B Γ Y ρ₀) (hw : ∀ q, 0 ≤ W' q) (hu : ∀ q, W' q ≤ W q)
    (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (i : I) :
    (L.charges S D Γ ρ₀ (L.prices S D B Y W) W i).Reduced
      (L.charges S D Γ ρ₀ (L.prices S D B Y W') W' i) :=
  Limits.reduced h.premium (prices_nn h.signal _ _ _ _ _) hw
    (fun q => add_le_add (price_mono h.board hw hu _ _ _ q) le_rfl) hu _ _ _ _ _

end Limits

end LinearCycles.ListChoice
end
