module

public import LinearCycles.ArcEvent
public import LinearCycles.Survive

/-! If a list passes its test then every feasible allocation loses less than one thousandth of the allowance. The surviving counts are accurate to 2.1 percent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable (D : Rules (Arc V) (Outcome X A)) {x : Draw X A}

omit [Fintype A] in
theorem list_accurate (h : ¬listFails a M D k T x) :
    |((observed (color X d) M (choices x)).card:ℝ) - meanCount X a M d| ≤ T/50 := by
  apply le_of_not_gt
  cases d
  · exact fun h' => h (.inl (.inl h'))
  exact fun h' => h (.inl (.inr h'))

omit [Fintype A] in
theorem list_loss (hk : 0 < k) (hr : D.rank k) (h : ¬listFails a M D k T x)
    {w : D.Id → ℝ} (hw : Feasible D.uses (fun i => D.fee i x) w) :
    ∑ j ∈ M, through D.uses w j < T/1000 := by
  by_contra! hc
  apply h
  right
  have hx := risk_of_feasible D.uses D.fee (member M)
    (by intro j; unfold member; split <;> norm_num)
    (Nat.cast_pos.mpr hk : 0 < (k:ℝ)) (by norm_num : (0:ℝ) < 1)
    (fun i => by exact_mod_cast hr i) (by intro j; unfold member; split <;> norm_num) hw
    (show T/1000 ≤ ∑ j, member M j * through D.uses w j by rwa [member_sum])
  rwa [mul_one] at hx

omit [Fintype A] in
theorem kept_accurate (hk : 0 < k) (hr : D.rank k) (h : ¬listFails a M D k T x)
    {w : D.Id → ℝ} (hw : Feasible D.uses (fun i => D.fee i x) w) :
    |((kept (color X) M D.uses (choices x) w d).card:ℝ) - meanCount X a M d| ≤
      21*T/1000 := by
  have h₁ := abs_le.mp (list_accurate a M d D h)
  have h₂ := list_loss a M D hk hr h hw
  have h₃ := Allocation.loss (color X) M D.uses (choices x) w hw.pos d
  have h₄ : ((kept (color X) M D.uses (choices x) w d).card:ℝ) ≤
      (observed (color X d) M (choices x)).card := Nat.cast_le.mpr (card_filter_le _ _)
  rw [abs_le]
  constructor <;> linarith

end LinearCycles.Sampling
end
