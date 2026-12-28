module

public import LinearCycles.CenterBalance

/-! Upper bounds and support for the balanced center weights. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

theorem Prune.Pruned.le_full (h : Pruned X K τ T R) (hk : Stochastic X K) : T ≤ full K := by
  intro a v b
  rcases h.discrete a v b with e | e
  · rw [e]; exact mul_nonneg (hk.nonneg _ _) (hk.nonneg _ _)
  exact e.le

theorem share_upper (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hs : τ^2 ≤ 1/2) (a v : V) :
    left (share T Z) a v ≤ (1+2*τ^2)*B*Q K a v ∧
    right (share T Z) a v ≤ (1+2*τ^2)*B*Q K a v := by
  have hq := Q_stochastic hk
  have h₀ := h.le_full hq
  exact ⟨(share_left c h hb hs a v).2.trans
    (mul_le_mul_of_nonneg_left (left_le hq h₀ a v) (by positivity)),
    (share_right c h hb hs a v).2.trans
    (mul_le_mul_of_nonneg_left (right_le hq h₀ a v) (by positivity))⟩

theorem share_lower (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/4)
    (a v : V) (he : ¬ R a v) : B*Q K a v/2 ≤ left (share T Z) a v := by
  have hq := Q_stochastic hk
  have hτ : τ^2 ≤ 1/2 := by nlinarith
  refine le_trans ?_ (share_left c h hb hτ a v).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.kept a v he).1
    (mul_nonneg (by linarith) hb.le))
  have hn : 1/2 ≤ (1-2*τ^2)*(1-τ) := by nlinarith [pow_pos hp 3]
  linarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hb.le (hq.nonneg a v))]

theorem factor_ratio (hp : 0 < τ) (hs : τ ≤ 1/10^6) :
    (1+2*τ^2)^2 ≤ (1+10*τ)*(1-2*τ) := by
  have hu : 1+2*τ^2 ≤ 1+τ := by nlinarith
  exact (pow_le_pow_left₀ (by positivity) hu 2).trans (by nlinarith)

theorem weight_upper (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    (e i j : V) :
    arcWeight T Z e i j ≤ (1+10*τ)*B^2 * two (Q K) i j := by
  have hq := Q_stochastic hk
  have hm := mass_positive h (by linarith) e
  have hτ : τ^2 ≤ 1/2 := by nlinarith
  have hh : (1+2*τ^2)^2 ≤ (1+10*τ) * mass T e := (factor_ratio hp hs).trans
    (mul_le_mul_of_nonneg_left (h.mass e) (by positivity))
  rw [arcWeight,div_le_iff₀ hm,conv,two,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro v _
  have h₀ : 0 ≤ left (share T Z) v j := sum_nonneg fun _ _ => share_nonneg h _ _ _
  have h₁ := (share_upper c h hk hb hτ i v).2
  have h₂ := (share_upper c h hk hb hτ v j).1
  have hq₁ := hq.nonneg i v
  have hq₂ := hq.nonneg v j
  refine (mul_le_mul h₁ h₂ h₀ (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ B^2 * Q K i v * Q K v j by positivity)]

theorem arc_span (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    {r : ℕ} (hg : Span X r K) (e : V) : Span X (6*r) (arcWeight T Z e) := by
  intro i j he
  have hn : two (Q K) i j ≠ 0 := by
    intro hz
    have h₀ := weight_nonnegative (Z := Z) h (by linarith) e i j
    have hu := weight_upper c h hk hb hp hs e i j
    rw [hz,mul_zero] at hu
    exact he (le_antisymm hu h₀)
  exact (hg.Q.two _ _ hn).mono (by omega)

end LinearCycles.Kernel
end
