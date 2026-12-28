module

public import LinearCycles.GuardRisk

/-! The actual windows have radius twice the common depth in pieces. Their charge over two experiments is at most two, including the root window when restoring it. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}

def spacing (N : ℕ) := 2*deepWidth N+1
def windowSize (r N : ℕ) := 6*deepWidth N*(r+3)
def siteLimit (N : ℕ) := ((N:ℝ)^((1:ℝ)/20))⁻¹

structure WindowScale (r N : ℕ) : Prop where
  large : 200 ≤ N
  depth : 1 ≤ deepWidth N
  cost : 8*(windowSize r N:ℝ) ≤ (N:ℝ)^((1:ℝ)/20)

theorem window_scale (r : ℕ) : ∀ᶠ N in atTop, WindowScale r N := by
  filter_upwards [eventually_ge_atTop 200,deep_large 1,
    polylog_small (by norm_num : (0:ℝ) < 1/20) (48*((r+3:ℕ):ℝ)) (by positivity)] with N hn hs hh
  refine ⟨hn,hs,le_trans (le_of_eq ?_) hh⟩
  unfold windowSize
  push_cast
  ring

variable (h : WindowScale r N)
include h

theorem WindowScale.pos : 0 < (N:ℝ) := by exact_mod_cast (by have := h.large; omega : 0 < N)

theorem WindowScale.fee (hr : ρ ≤ siteLimit N) : exp (2*(windowSize r N:ℝ)*ρ) ≤ exp (1/4) := by
  have hp := h.pos
  refine exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ 2*(windowSize r N:ℝ))).trans ?_)
  rw [siteLimit,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [h.cost]

theorem WindowScale.charge (hr : ρ ≤ siteLimit N) (hc : c₀ ≤ exp (1/4)) :
    c₀*exp (2*(windowSize r N:ℝ)*ρ) ≤ 2 := by
  refine (mul_le_mul hc (h.fee hr) (exp_pos _).le (exp_pos _).le).trans ?_
  rw [← exp_add]
  have hh : exp ((1:ℝ)/4+1/4)^2 ≤ 3 := by
    rw [← exp_nat_mul]
    norm_num
    exact exp_one_lt_three.le
  nlinarith

theorem WindowScale.rate : siteLimit N ≤ 1 := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast h.large
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))

omit h in
theorem slots_window (h : WindowScale p.radius N) (Q : Slots (Place p) V)
    (hp : ∀ a, Q.pos a = a.1) : Q.bounded (spacing N) (windowSize p.radius N) := by
  intro a
  have hh : Q.window (spacing N) a ⊆
      Ico (a.1-spacing N) (a.1+spacing N) ×ˢ (univ : Finset (Fin (p.radius+3))) := by
    intro b hb
    have he := (mem_filter.mp hb).2
    simp only [far,hp] at he
    exact mem_product.mpr ⟨mem_Ico.mpr (by omega),mem_univ _⟩
  refine (card_le_card hh).trans ?_
  rw [card_product,Nat.card_Ico,card_univ,Fintype.card_fin,windowSize]
  exact Nat.mul_le_mul_right _ (by unfold spacing; have := h.depth; omega)

end LinearCycles.Guards
end
