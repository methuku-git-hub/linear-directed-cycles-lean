module

public import LinearCycles.LiveTotals
public import LinearCycles.GuardPowers

/-! One factor of exp(N¹⁵) pays for the entire marked family, including every subset of separated slots and every assignment of its labels. The same allowance can be spent repeatedly on local choices. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

def allowance (N k : ℕ) := (N:ℝ)^20 - k*(N:ℝ)^15

theorem budget_step (N k : ℕ) : (N:ℝ)^15 + allowance N (k+1) = allowance N k := by
  unfold allowance
  push_cast
  ring

theorem budget_mono {l k : ℕ} (h : l ≤ k) : allowance N k ≤ allowance N l :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _

theorem budget_left (hn : 200 ≤ N) {k : ℕ} (hk : k ≤ 100) : (N:ℝ)^19 ≤ allowance N k := by
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hu : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  have hb := mul_le_mul hu (pow_le_pow_right₀ h (by decide : 15 ≤ 19))
    (by positivity) (by norm_num)
  unfold allowance
  linarith only [hb,power_pay (k := 19) (l := 20) hn (by decide),show 0 ≤ (N:ℝ)^19 by positivity]

theorem pattern_budget (hn : 200 ≤ N) {D₀ : Finset I} (hd : D₀.card ≤ N^2)
    (hy : (Y.card:ℝ) ≤ exp ((N:ℝ)^10)) :
    ((shortSets (D₀ ×ˢ Y) D₀.card).card:ℝ) ≤ exp ((N:ℝ)^15) := by
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hm : (D₀.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hd
  have hg : (D₀.card:ℝ) ≤ exp ((N:ℝ)^10) :=
    hm.trans ((pow_le_pow_right₀ h (by decide : 2 ≤ 10)).trans (le_trans
      (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)))
  have hc : ((D₀ ×ˢ Y).card:ℝ) ≤ exp ((N:ℝ)^10 + (N:ℝ)^10) := by
    rw [card_product,Nat.cast_mul,exp_add]
    exact mul_le_mul hg hy (by positivity) (exp_pos _).le
  refine (shortSets_size hc (by positivity)).trans (exp_le_exp.mpr ?_)
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  have hu := one_le_pow₀ h (n := 10)
  have hp := power_pay (k := 2+10) (l := 15) hn (by decide)
  rw [pow_add] at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hu (sq_nonneg (N:ℝ)),sq_nonneg (N:ℝ)]

variable {c₀ : ℝ} {E : Experiment P V ρ δ N} {S : Finset ι}
    {A : Finset (I × V)} {J : ℕ → ι} {x y : ∀ i, Ω i}
namespace Collection
variable (F : Collection E I ν D K c₀ M) {z : ν}
variable [Fintype ν] {F} (h : F.Local S Y)
include h

theorem Local.risk (hn : 200 ≤ N) (hd : F.domain.card ≤ N^2)
    (hy : (Y.card:ℝ) ≤ exp ((N:ℝ)^10)) (ht : 0 < t)
    (hp : ∀ A, (independent P).prob (F.failure A J n U b t) ≤ exp (-((N:ℝ)^20))) :
    (independent P).prob (fun x => ¬∀ A, ¬F.failure A J n U b t x) ≤ exp (-allowance N 1) := by
  have hb : (N:ℝ)^15 + allowance N 1 ≤ (N:ℝ)^20 := by simp [allowance]
  refine le_trans (le_of_eq (prob_on_support P ?_)) (union_estimate _ _ (fun A => F.failure A J n U b t)
    (fun A _ => hp A) (pattern_budget hn hd hy) hb)
  intro x hx
  simp only [not_forall,not_not]
  exact exists_congr fun A => (and_iff_right_of_imp (h.failure_mem hx ht)).symm

end Collection

end LinearCycles.Guards
end
