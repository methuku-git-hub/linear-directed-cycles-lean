module

public import LinearCycles.Thresholds

/-! A finite replacement for both limiting arguments in the reduction
to a large fixed forward ball. -/

public section
open DirectedCycles Real
namespace LinearCycles.Scale
variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u : ℕ} (h : Scale u)
include h

theorem coarse_growth (ht : VertexTransitive X) (hH : growth X e (u^60) ≤ (u:ℝ)^40)
    (hs : SlowBounds X e u) : growth X e (u^16) ≤ 1601 * log u := by
  have hp := h.pos
  have top : ∀ r : ℕ, u^60 ≤ r → r ≤ 2*u^60 →
      growth X e r ≤ 100 * log r + r * (1/(u:ℝ)^17) := by
    intro r hlo hhi
    rw [two_mul] at hhi
    have hx := (growth_mono X e hhi).trans (growth_subadd ht e _ _)
    have hr : (u:ℝ)^60 ≤ r := by exact_mod_cast hlo
    have h1 : 1 ≤ (r:ℝ) := le_trans (by linarith [h.big,h.self_le' 60 (by decide)]) hr
    have hd : 2 * (u:ℝ)^40 ≤ r * (1/(u:ℝ)^17) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      calc
        _ = 2 * (u:ℝ)^57 := by ring
        _ ≤ (u:ℝ)^3 * (u:ℝ)^57 := mul_le_mul_of_nonneg_right
          (by linarith [h.big,h.self_le' 3 (by decide)]) (by positivity)
        _ = (u:ℝ)^60 := by ring
        _ ≤ _ := hr
    linarith [log_nonneg h1]
  have hb := propagate (growth X e) 100 _ (u^12) (u^60)
    (h.large.trans (h.self_le _ (by decide))) (by norm_num) (by norm_num)
    (h.inv_bound (k := 17) (by decide)) top
    (fun r hr h' hd => (hs r hr h' hd).trans (h.coarse ht hH hr)) (u^16)
    (h.le_pow (by decide)) ((h.le_pow (by decide : 16 ≤ 60)).trans (by omega))
  rw [Nat.cast_pow, log_pow] at hb
  have hn : (u:ℝ)^16 * (1/(u:ℝ)^17) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact h.le_pow' (by decide)
  norm_num at hb hn
  linarith [h.one]

theorem below (ht : VertexTransitive X) (k : ℕ) (a : ℝ) (ha : a ≤ 1601)
    (hb : growth X e (u^(k+1)) ≤ a * log u) :
    growth (undirected X) e (u^k) ≤ (a+1) * log u := by
  have hp := h.pos
  have hc : 4 * ((u^k:ℕ):ℝ) * growth X e (u^(k+1)) ≤ ((u^(k+1):ℕ):ℝ) := by
    push_cast
    rw [pow_succ (u:ℝ)]
    have hg : 4 * growth X e (u^(k+1)) ≤ (u:ℝ) := by
      linarith [h.log_small, h.one, mul_le_mul_of_nonneg_right ha (by linarith [h.one] : 0 ≤ log u)]
    linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (u:ℝ)^k)]
  have hh := growth_overlap ht _ _ e (Nat.one_le_iff_ne_zero.mpr (by positivity))
    (by positivity) hc
  linarith [h.log_le (a := 2) (by norm_num) (by norm_num)]

theorem fine_growth (ht : VertexTransitive X) (hH : growth X e (u^60) ≤ (u:ℝ)^40)
    (hs : SlowBounds X e u) : growth X e (u^12) ≤ 31 * log u := by
  have hp := h.pos
  have h16 := h.coarse_growth ht hH hs
  have h15 : growth (undirected X) e (u^15) ≤ 20000 * log u := by
    linarith [h.below ht 15 1601 le_rfl h16,h.one]
  have top : ∀ r : ℕ, u^14 ≤ r → r ≤ 2*u^14 →
      growth X e r ≤ 5/2 * log r + r * (1/(u:ℝ)^13) := by
    intro r hlo hhi
    have ht' : r ≤ u^16 := by
      refine hhi.trans ?_
      rw [show u^16 = u^2*u^14 by ring]
      exact Nat.mul_le_mul_right _ (le_trans (by have := h.large; omega) (h.self_le 2 (by decide)))
    have hx := (growth_mono X e ht').trans h16
    have hr : (u:ℝ)^14 ≤ r := by exact_mod_cast hlo
    have h1 : 1 ≤ (r:ℝ) := le_trans (by linarith [h.big,h.self_le' 14 (by decide)]) hr
    have hd : (u:ℝ) ≤ r * (1/(u:ℝ)^13) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      exact (show (u:ℝ)*u^13 = (u:ℝ)^14 by ring).trans_le hr
    linarith [log_nonneg h1,h.log_small,h.one]
  have hb := propagate (growth X e) (5/2) _ (u^12) (u^14)
    (h.large.trans (h.self_le _ (by decide))) (by norm_num) (by norm_num)
    (h.inv_bound (k := 13) (by decide)) top
    (fun r hr h' hd => (hs r hr (h'.trans_le (h.le_pow (by decide))) hd).trans (h.fine h15 hr h'))
    (u^12) le_rfl ((h.le_pow (by decide : 12 ≤ 14)).trans (by omega))
  rw [Nat.cast_pow, log_pow] at hb
  have hn : (u:ℝ)^12 * (1/(u:ℝ)^13) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact h.le_pow' (by decide)
  norm_num at hb hn
  linarith [h.one]

theorem cubic (ht : VertexTransitive X) (hH : growth X e (u^60) ≤ (u:ℝ)^40)
    (hs : SlowBounds X e u) : Nat.card (relationBall (undirected X) e (u^11)) ≤ u^32 := by
  have hb := h.below ht 11 31 (by norm_num) (h.fine_growth ht hH hs)
  have hp := h.pos
  have hp' : 0 < (Nat.card (relationBall (undirected X) e (u^11)) : ℝ) := by
    exact_mod_cast (relationBall_card_bounds (undirected X) e (u^11)).1
  have he : (Nat.card (relationBall (undirected X) e (u^11)) : ℝ) ≤ (u:ℝ)^32 := by
    apply (log_le_log_iff hp' (by positivity)).mp
    rw [log_pow]
    norm_num
    exact hb.trans (by norm_num)
  exact_mod_cast he

end LinearCycles.Scale
