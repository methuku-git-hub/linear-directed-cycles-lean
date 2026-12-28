module

public import LinearCycles.Capacity
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A tail estimate for simultaneous allocations. The integer moment
order is the ceiling of u/(2c), even when the quotient is below one. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J : Type} (U : I → Finset J)
variable [Fintype I]

def large (f : I → ℝ) (u c : ℝ) :=
  ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ f i) ∧
    (∀ i, ∑ j with ¬Disjoint (U i) (U j), a j ≤ c) ∧ u ≤ ∑ i, a i

theorem large_moment {u c : ℝ} (hu : 0 < u) (hc : 0 < c)
    (f : I → ℝ) (hf : large U f u c) :
    (u/2)^⌈u/(2*c)⌉₊ ≤ moment U f ⌈u/(2*c)⌉₊ univ := by
  obtain ⟨a,ha,hb,hc',hs⟩ := hf
  have he := Nat.ceil_lt_add_one (show 0 ≤ u/(2*c) by positivity)
  have hx := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp (sub_lt_iff_lt_add.mpr he)
  exact lower U f a ha hb (by positivity) hc.le _ _ hc' (by linarith)

theorem fifth_power (u c : ℝ) (hu : 0 < u) (_hc : 0 < c) :
    (u/10)^⌈u/(2*c)⌉₊ ≤ exp (-(u/(2*c))) * (u/2)^⌈u/(2*c)⌉₊ := by
  let m := ⌈u/(2*c)⌉₊
  have h₁ : u/10 ≤ exp (-1)*(u/2) := by
    rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith [exp_one_lt_three]
  have h₂ : exp (-1)^m ≤ exp (-(u/(2*c))) := by
    rw [← exp_nat_mul,mul_neg_one]
    exact exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))
  have hh := pow_le_pow_left₀ (by positivity) h₁ m
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (S : I → Finset ι)

theorem disjoint_tail (f : I → (∀ i, Ω i) → ℝ)
    (hn : ∀ i x, 0 ≤ f i x)
    (hd : ∀ i, Depends (S i) (f i))
    (hi : ∀ i j, Disjoint (U i) (U j) → Disjoint (S i) (S j))
    {u c : ℝ} (hu : 0 < u) (hc : 0 < c)
    (he : (∑ i, (independent P).mean (f i)) ≤ u/10) :
    (independent P).prob (fun x => large U (fun i => f i x) u c) ≤ exp (-(u/(2*c))) := by
  let m := ⌈u/(2*c)⌉₊
  let M := fun x => moment U (fun i => f i x) m univ
  have hm : (independent P).mean M ≤ (u/10)^m :=
    (moment_mean U P S f hd hi m univ).trans_le
      (upper U _ (fun i => (independent P).ge_zero (hn i)) m _ he)
  apply le_of_mul_le_mul_right _ (show 0 < (u/2)^m by positivity)
  refine le_trans ?_ (hm.trans (fifth_power u c hu hc))
  rw [prob,← Law.scale_right]
  refine Law.mono _ fun x => ?_
  split
  next h => rw [one_mul]; exact large_moment U hu hc _ h
  rw [zero_mul]
  exact nonneg U _ (fun i => hn i x) m _

end LinearCycles.Allocation
end
