module

public import LinearCycles.InsertionMoment

/-! At the prescribed height, every fixed power of the number of possible indices and the inverse decay is smaller than every positive power of the size parameter. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
open Filter

def topIndex (N : ℕ) := ⌈100000 * log (N:ℝ)⌉₊

def overhead (h : ℕ) := (1+(h:ℝ))*scaleCost h

theorem top_lower (N : ℕ) : 100000 * log (N:ℝ) ≤ topIndex N :=
  Nat.le_ceil _

theorem top_upper (hn : 1 ≤ log (N:ℝ)) : 1+(topIndex N:ℝ) ≤ 100002 * log N := by
  have hh : 0 ≤ 100000 * log (N:ℝ) := by linarith
  unfold topIndex
  linarith only [hn,Nat.ceil_lt_add_one hh]

theorem top_limit : Tendsto topIndex atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually (eventually_ge_atTop (b:ℝ))] with N hn
  change (b:ℝ) ≤ log N at hn
  refine Nat.cast_le (α := ℝ) |>.mp ?_
  linarith only [hn,top_lower N,Nat.cast_nonneg (α := ℝ) b]

theorem overhead_eq (h : ℕ) :
    overhead h = exp (log (1+(h:ℝ)) + 2 * log (1+(h:ℝ))^2) := by
  rw [overhead,scaleCost,psi,← exp_nat_mul,← exp_neg,exp_add,exp_log (by positivity)]
  push_cast
  ring_nf

theorem overhead_large (h : ℕ) :
    1+(h:ℝ) ≤ overhead h ∧ scaleCost h ≤ overhead h :=
  ⟨le_mul_of_one_le_right (by positivity) (cost_at_least_one h),
    le_mul_of_one_le_left (scale_pos _).le (by simp)⟩

theorem overhead_power {ε : ℝ} (he : 0 < ε) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, overhead (topIndex N) ^ b ≤ (N:ℝ)^ε := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun N : ℕ => 1+(topIndex N:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop.comp top_limit)
  have hs := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (by positivity : 0 < ε / (400000*((b:ℝ)+1)))
  filter_upwards [hh.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    ht.eventually hs] with N hn hn' hl hu
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn'
  change 1 ≤ log (N:ℝ) at hn
  change 1 ≤ log (1+(topIndex N:ℝ)) at hl
  simp only [rpow_natCast,rpow_one,norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ log (1+(topIndex N:ℝ))^2),abs_of_nonneg (by positivity : 0 ≤ 1+(topIndex N:ℝ))] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hu
  rw [overhead_eq,← exp_nat_mul,rpow_def_of_pos hp,exp_le_exp]
  have hm : log (1+(topIndex N:ℝ)) ≤ log (1+(topIndex N:ℝ))^2 := by nlinarith only [hl]
  linarith only [hu,mul_le_mul_of_nonneg_left (top_upper hn) he.le,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) b),
    sq_nonneg (log (1+(topIndex N:ℝ))),mul_nonneg he.le (zero_le_one.trans hn)]

end Scheme

end LinearCycles.ListChoice
end
