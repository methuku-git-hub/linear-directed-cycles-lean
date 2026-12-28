module

public import LinearCycles.WalkCycle

/-! A finite form of the reduction to a large fixed forward ball.
The linear fraction is chosen before the graph and the root. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u r : ℕ}

def ceilingBudget (u : ℕ) := max (20000*log u) (20000*(u:ℝ)^60*(log 2 + (u:ℝ)^40))

theorem large_scale (hp : 0 < u) (hu : 10^130 ≤ log u) : Scale u := by
  have hx : 0 < (u:ℝ) := by exact_mod_cast hp
  have hh := log_le_sub_one_of_pos hx
  refine ⟨?_,by linarith,?_⟩
  · exact_mod_cast (by linarith : (10:ℝ)^10 ≤ u)
  have he := Real.pow_div_factorial_le_exp (log u) (by linarith : 0 ≤ log u) 5
  rw [exp_log hx] at he
  norm_num [Nat.factorial] at he
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (log u)^4),
    show 0 ≤ (log u)^4 by positivity]

theorem price_lower (h : Scale u) (ht : VertexTransitive X)
    (hH : growth X e (u^60) ≤ (u:ℝ)^40) (hr : u^12 ≤ r) (hr' : r < u^60) :
    Tests.density (u^60) (ceilingBudget u) ≤ Tests.density r (budget X e u r) := by
  have hp := h.pos
  have hL : 0 < budget X e u r := lt_of_lt_of_le (by linarith [h.one]) (le_max_left _ _)
  have hv : budget X e u r ≤ ceilingBudget u := by
    have ha := (growth_mono X e (show 1 ≤ u^60 from le_trans h.pos (h.self_le 60 (by decide)))).trans hH
    apply max_le_max le_rfl
    refine (growth_degree ht e _).trans ?_
    push_cast
    have hs := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have hr'' : (r:ℝ) ≤ (u:ℝ)^60 := by exact_mod_cast hr'.le
    exact mul_le_mul_of_nonneg_left (add_le_add_right ha _) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr'' (by norm_num)) (by positivity))
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity) hr
  unfold Tests.density
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem large_forward :
    ∃ N : ℕ, ∀ u ≥ N, ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (∃ C : Cycle X, δ * (Nat.card V : ℝ) ≤ C.length) ∨
        exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) := by
  obtain ⟨u₀,h₀⟩ := fixed_scale
  obtain ⟨a,ha⟩ := exists_nat_gt (exp (10^130))
  refine ⟨max u₀ a,?_⟩
  intro u hu
  have he := ha.trans_le (by exact_mod_cast (le_max_right _ _).trans hu : (a:ℝ) ≤ u)
  have hpos := (exp_pos _).trans he
  have hl : 10^130 ≤ log u := (le_log_iff_exp_le hpos).mpr he.le
  have h := large_scale (Nat.cast_pos.mp hpos) hl
  obtain ⟨δ,hδ,hg⟩ := h₀ u ((le_max_left _ _).trans hu) h
  let p := Tests.density (u^60) (ceilingBudget u)
  have hb : 0 < ceilingBudget u := lt_of_lt_of_le (by linarith : 0 < 20000*log u) (le_max_left _ _)
  have hup := h.pos
  have hp : 0 < p := by unfold p Tests.density; positivity
  refine ⟨min δ (p/2),lt_min hδ (by positivity),?_⟩
  intro V _ X e hn hc ht
  rcases hg V X e hn hc ht with ⟨c,hc⟩|hh|hv
  · exact Or.inl ⟨c,(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hc⟩
  · exact Or.inr hh
  by_cases hx : exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60))
  · exact Or.inr hx
  have ht' : 0 < (Nat.card (relationBall X e (u^60)) : ℝ) := by
    exact_mod_cast (relationBall_card_bounds X e _).1
  have hH : growth X e (u^60) ≤ (u:ℝ)^40 := (log_le_iff_le_exp ht').mpr (le_of_not_gt hx)
  let τ : ℝ := 1/10^15
  have hτ : 0 < τ := by unfold τ; norm_num
  have hτ' : τ ≤ 1/10^6 := by unfold τ; norm_num
  have hl' : 10^6 ≤ log u := by linarith
  have hf := slow_centers ht h hτ (by linarith)
    (by unfold τ; linarith) hv
  have hn' := network_of_sample hl' h hτ hτ' hc ht hf
  obtain ⟨r,hr,hr',c,hc'⟩ := Tests.covered_cycle h (by linarith) (by omega) ht hτ
    (le_refl τ) (cover_scale hl' h hτ hτ' ht hn')
  have hw : p ≤ Tests.density r (budget X e u r) := price_lower h ht hH hr hr'
  refine Or.inl ⟨c,le_trans ?_ hc'⟩
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by gcongr)) (by positivity)

end LinearCycles
end
