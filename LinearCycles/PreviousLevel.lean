module

public import LinearCycles.LevelOrder

/-! The common endpoints decrease for all sufficiently large indices. Bound both the distant weight and the influence of all earlier indices in terms of the new index. -/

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
open Filter

theorem previous_large : ∀ᶠ h : ℕ in atTop,
    (1+(previous h:ℝ))^2 ≤ 1+(h:ℝ) ∧ previous h < h := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/484)
  have ht : Tendsto (fun h : ℕ => 1+(h:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun h => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hl,eventually_ge_atTop 2] with h hh hp
  have hn : 2 ≤ (h:ℝ) := by exact_mod_cast hp
  have ha : 1 ≤ log (1+(h:ℝ)) := (le_log_iff_exp_le (by positivity)).mpr
    (exp_one_lt_three.le.trans (by linarith only [hn]))
  simp only [rpow_natCast,rpow_one,norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ log (1+(h:ℝ))^4),abs_of_nonneg (by positivity : 0 ≤ 1+(h:ℝ))] at hh
  have he : 1+(previous h:ℝ) ≤ 22 * log (1+(h:ℝ))^2 := by
    unfold previous
    linarith only [one_le_pow₀ ha (n := 2),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * log (1+(h:ℝ))^2)]
  have hg : (1+(previous h:ℝ))^2 ≤ 1+(h:ℝ) := by
    linarith only [hh,pow_le_pow_left₀ (by positivity) he 2]
  refine ⟨hg,Nat.cast_lt (α := ℝ) |>.mp ?_⟩
  nlinarith only [hg,hn,sq_nonneg (previous h:ℝ)]

theorem previous_start : ∃ J : ℕ, 16 ≤ J ∧ ∀ h > J,
    (1+(previous h:ℝ))^2 ≤ 1+(h:ℝ) ∧ previous h < h := by
  obtain ⟨J,hj⟩ := eventually_atTop.1 previous_large
  exact ⟨max J 16,le_max_right _ _,fun h hh => hj h ((le_max_left _ _).trans hh.le)⟩

theorem previous_decay (h : ℕ) : exp (-(previous h:ℝ)) ≤ psi h ^ 20 := by
  rw [psi,← exp_nat_mul,exp_le_exp]
  norm_num
  exact Nat.le_ceil (20 * log (1+(h:ℝ))^2)

theorem previous_cost (hi : (1+(previous h:ℝ))^2 ≤ 1+(h:ℝ)) :
    psi h ≤ psi (previous h) ^ 4 := by
  have hh := log_le_log (by positivity) hi
  rw [log_pow] at hh
  push_cast at hh
  rw [psi,psi,← exp_nat_mul,exp_le_exp]
  push_cast
  have hn := log_nonneg (by simp : (1:ℝ) ≤ 1 + (previous h:ℝ))
  nlinarith only [hh,hn]

end Scheme

end LinearCycles.ListChoice
end
