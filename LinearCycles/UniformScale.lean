module

public import LinearCycles.PowerSmoothing

/-! Choose the scale before the graph. Both the window comparisons and the exponential displacement estimate then hold at all possible active lengths. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {u : ℕ}

structure UniformScale (α ε : ℝ) (C B u : ℕ) : Prop where
  dimensions : ∀ R, shortEnd u < R → Dimensions α ε C B R
  atom : ∀ R : ℕ, u ≤ 4*R → 200*(2*(C:ℝ)+10) ≤ α*√(R:ℝ)

theorem scale_exists (C : ℕ) (hb : 101 ≤ B) (hp : 0 < α) (ha : α ≤ 1/10^24)
    (he : ε ≤ 1/10^24) : ∀ᶠ u in atTop, UniformScale α ε C B u := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (dimensions_large C hb ha he)
  obtain ⟨n,hn⟩ := exists_nat_gt ((200*(2*(C:ℝ)+10)/α)^2)
  filter_upwards [eventually_ge_atTop (4*N),eventually_ge_atTop (4*n)] with u hu hv
  constructor
  · intro R hr
    have hx : u ≤ u^40 := Nat.le_self_pow (by decide) u
    unfold shortEnd at hr
    exact hN _ (by omega)
  intro R hR
  rw [mul_comm α,← div_le_iff₀ hp,le_sqrt (by positivity) (by positivity)]
  exact hn.le.trans (by exact_mod_cast (by omega : n ≤ R))

theorem UniformScale.large (g : UniformScale α ε C B u) (hr : shortEnd u < R) :
    1 ≤ cutRoot B R := le_trans (by norm_num) (g.dimensions R hr).large

end LinearCycles.Pieces
end
