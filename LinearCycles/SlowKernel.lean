module

public import LinearCycles.Kernels
public import LinearCycles.FixedScale

/-! Uniform steps in a forward ball. This gives the middle and row tests
at the fixed scale arising from a violation of the logarithmic inequality. -/

@[expose] public section
open DirectedCycles Real
open scoped Classical
namespace LinearCycles

variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u : ℕ}

theorem slow_rows (ht : VertexTransitive X) (r : ℕ)
    (hs : growth X e (r+1) - growth X e r ≤ 1/10^6)
    (x y : V) (hxy : X x y) :
    Kernel.variation (Kernel.two (uniformBall X e r)) x y ≤ 1/10^4 := by
  have hp := positive_ball X r e
  have hq := positive_ball X (r+1) e
  unfold growth at hs
  rw [← card_ball,← card_ball,← log_div hq.ne' hp.ne'] at hs
  have hx := (log_le_iff_le_exp (div_pos hq hp)).mp hs
  have he := hx.trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  apply le_trans (Kernel.contract (uniform_law ht r e) x y)
  apply le_trans (uniform_variation ht e r hxy)
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  linarith [(div_le_iff₀ hp).mp he]

theorem violation_size (h : Scale u) (r : ℕ) (hr : u^12 ≤ r)
    (hv : 2 * log (10*r : ℝ) + 11 * log (budget X e u r) <
        2 * growth X e r - growth X e (2*r)) :
    ((ball X (2*r) e).card:ℝ) * ((10*r : ℝ)^2 * budget X e u r^10) * budget X e u r <
      ((ball X r e).card:ℝ)^2 := by
  have hp := positive_ball X r e
  have hq := positive_ball X (2*r) e
  have ha := h.pos
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hb : 0 < budget X e u r :=
    lt_of_lt_of_le (by linarith [h.one]) (le_max_left _ _)
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  unfold growth at hv
  rw [← card_ball,← card_ball] at hv
  rw [log_mul (by positivity) hb.ne',log_mul hq.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  linarith

theorem uniform_support (X : Digraph V) (e : V) (r : ℕ) (a v : V)
    (h : uniformBall X e r a v ≠ 0) : ReachWithin X r a v := by
  apply (relationBall_iff_reachWithin _ _ _ _).mp
  apply (mem_ball _ _ _).mp
  by_contra hn
  exact h (ite_eq_right hn)

theorem uniform_middle (ht : VertexTransitive X) (r : ℕ) (a : V)
    {D L : ℝ} (hd : 0 < D) (hl : 1 ≤ L)
    (he : ((ball X (2*r) e).card:ℝ) * D * L < ((ball X r e).card:ℝ)^2) :
    D < (ball X r e).card ∧ Kernel.badMiddle (uniformBall X e r) D a < 1/L := by
  have hp := positive_ball X r e
  have hq := positive_ball X (2*r) e
  have hm : ((ball X r e).card:ℝ) ≤ (ball X (2*r) e).card := by
    rw [card_ball,card_ball]
    exact_mod_cast ball_mono X e (show r ≤ 2*r by omega)
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    rw [← sq]
    apply lt_of_le_of_lt _ he
    exact (mul_le_mul_of_nonneg_right hm hd.le).trans (le_mul_of_one_le_right
      (mul_nonneg hq.le hd.le) hl)
  have hs : ∀ v b, uniformBall X e r a v ≠ 0 → uniformBall X e r v b ≠ 0 →
      b ∈ ball X (2*r) a := by
    intro v b h1 h2
    rw [mem_ball,relationBall_iff_reachWithin,two_mul]
    exact (uniform_support X e r a v h1).trans (uniform_support X e r v b h2)
  apply lt_of_le_of_lt (Kernel.rare_middle (uniform_law ht r e) a _ hs hd
    (inv_pos.mpr hp).le (uniform_bound X e r))
  rw [ball_rows ht _ a e, inv_pow, ← mul_assoc, ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) (by linarith)]
  simpa using he

/-- Both fixed-scale tests, with the actual invariant one-step kernel.
The exceptional mass is controlled for every start, hence also on average. -/
theorem slow_kernel (ht : VertexTransitive X) (h : Scale u) (hv : SlowViolation X e u) :
    ∃ r : ℕ, u^12 ≤ r ∧ r < u^60 ∧
    let L := budget X e u r
    let D := (10*r : ℝ)^2 * L^10
    let K := uniformBall X e r
    20000 * log u ≤ L ∧ growth (undirected X) e (20000*r) ≤ L ∧
    Kernel.Stochastic X K ∧ (∀ a b, K a b ≠ 0 → ReachWithin X r a b) ∧
    (∀ a b, X a b → Kernel.variation (Kernel.two K) a b ≤ 1/10^4) ∧
    (∀ a b, K a b < D⁻¹) ∧ (∀ a, Kernel.badMiddle K D a < 1/L) := by
  obtain ⟨r,hr,hr',hs,he⟩ := hv
  have hp := h.pos
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hl : 1 ≤ budget X e u r := le_trans (by linarith [h.one]) (le_max_left _ _)
  have hd : 0 < (10*r : ℝ)^2 * budget X e u r^10 := by positivity
  have hm := fun a => uniform_middle ht r a hd hl (violation_size h r hr he)
  refine ⟨r,hr,hr',le_max_left _ _,le_max_right _ _,uniform_law ht r e,uniform_support X e r,
    slow_rows ht r hs,?_,fun a => (hm a).2⟩
  intro a b
  exact lt_of_le_of_lt (uniform_bound X e r a b)
    (by simpa only [one_div] using one_div_lt_one_div_of_lt hd (hm a).1)

end LinearCycles
