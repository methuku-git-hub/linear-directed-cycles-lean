module

public import LinearCycles.ExposureProduct

/-! Represent one activation as a sum supported on one coordinate. Only that coordinate contributes to the common charge. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v z : V} {N : ℕ}
    {s : State I V Ω} {T : I → V → ℝ} {p : ℝ} {Λ : ∀ i, Law (Option (Ω i))}
    {x : Proposals Ω} {B C : V → ℝ} {θ u : ℝ} {q : Item Ω}
    {P : Law (Proposals Ω)}
variable {F : ∀ i, Option (Ω i) → ℝ} {a : Option (Ω i)} {e : ℝ}

def onBit {O : Type} (a : Option O) : ℝ := if a = none then 0 else 1

def activate (Ω : I → Type) (i l : I) (a : Option (Ω l)) : ℝ :=
  if l = i then onBit a else 0

theorem bit_range {O : Type} (a : Option O) : 0 ≤ onBit a ∧ onBit a ≤ 1 := by
  unfold onBit
  split <;> norm_num

theorem bit_square {O : Type} (a : Option O) : onBit a * onBit a = onBit a := by
  unfold onBit
  split <;> norm_num

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem activation_nn (i l : I) (a : Option (Ω l)) : 0 ≤ activate Ω i l a := by
  unfold activate
  split <;> [exact (bit_range a).1;exact le_rfl]

omit [∀ i, Fintype (Ω i)] in
theorem activation_sum (i : I) (x : Proposals Ω) :
    (∑ l, activate Ω i l (x l)) = onBit (x i) := by simp [activate]

namespace Trial
variable (ha : D.Trial s p)

omit [Fintype I] in
theorem bit_mean (i : I) : (ha.law i).mean onBit = if i ∈ s.waiting then p else 0 := by
  rw [← ha.active_prob]
  refine (ha.law i).congr fun a _ => ?_
  by_cases he : a = none <;> simp [he,onBit]

theorem bit_probability (i : I) :
    (independent ha.law).mean (fun x => onBit (x i)) = if i ∈ s.waiting then p else 0 :=
  (coordinate_mean ha.law i onBit).trans (ha.bit_mean i)

omit [Fintype I] in
theorem bit_le (i : I) : (ha.law i).mean onBit ≤ p := by
  rw [ha.bit_mean]
  split <;> [exact le_rfl;exact ha.pos.le]

theorem activation_mean (i : I) : (∑ l, (ha.law l).mean (activate Ω i l)) ≤ p := by
  rw [← sum_mean ha.law (activate Ω i),funext (activation_sum i),ha.bit_probability]
  split <;> [exact le_rfl;exact ha.pos.le]

theorem activation_charge (i : I) (v : V) :
    D.jointCharge ha.law (activate Ω i) v ≤ 2*p*D.site s i v := by
  unfold jointCharge
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · refine le_trans ?_ (ha.site i v)
    rw [← D.mean_seen ha.law]
    refine (ha.law i).mono fun a => ?_
    simp only [activate,↓reduceIte]
    exact mul_le_of_le_one_right (D.seen_nn _ _ _) (bit_range _).2
  intro l _ hl
  simp [activate,hl]

end Trial

end Lists

end LinearCycles.ListChoice
end
