module

public import LinearCycles.ArcKeep
public import LinearCycles.TestBudget

/-! Numerical allowances for simultaneous tests. The loss exponent pays for both the rank of the constraints and the number of locations in the description. -/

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
open Region
variable {r F : ℕ} {U : Record.Decoder V} {Z : Finset V} {W : Kernel V} {τ m ℓ : ℝ}

structure ListScale (k : ℕ) (p m ℓ : ℝ) : Prop where
  rank : 0 < k
  big : 10^18 ≤ ℓ
  rate : 0 < p
  mass : 0 < m
  enough : 10^12*ℓ * (50000*(k:ℝ)^2 * (8*ℓ+4)) ≤ p*m

theorem list_exponent (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (ht : 50000*(k:ℝ)^2*(8*ℓ+4)*n ≤ T) :
    5*exp (-(T/(50000*(k:ℝ)^2))) ≤ exp (-(8*ℓ)*n) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 5 ≤ exp 4 := by linarith [add_one_le_exp 4]
  refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hu : (8*ℓ+4)*n ≤ T/(50000*(k:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ht]
  linarith

variable (h : ListScale k p m ℓ) (net : Network X r τ m Z W) (hs : τ ≤ 1/10^6)

include h net hs in
theorem list_mass (l : Test Z (admissible X r U ℓ m Z W F)) :
    50000*(k:ℝ)^2*(8*ℓ+4)*(places l).card ≤ p * Tests.budget X r U ℓ W l := by
  have hL : 0 < ℓ := by linarith [h.big]
  apply le_of_mul_le_mul_left _ (show 0 < 10^12*ℓ by positivity)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h.enough (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc p,mul_left_comm (10^12*ℓ)]
  exact mul_le_mul_of_nonneg_left (Tests.mass net hs h.mass h.big U l) h.rate.le

end LinearCycles.Sampling
end
