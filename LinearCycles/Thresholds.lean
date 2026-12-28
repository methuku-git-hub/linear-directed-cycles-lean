module

public import LinearCycles.Slow

/-! Constants for two applications of the slow-step argument. -/

@[expose] public section
open DirectedCycles Real
namespace LinearCycles

variable {V : Type} [Fintype V] {X : Digraph V} {e : V}

noncomputable def budget (X : Digraph V) (e : V) (u r : ℕ) :=
  max (20000 * log u) (growth (undirected X) e (20000*r))

def SlowBounds (X : Digraph V) (e : V) (u : ℕ) :=
  ∀ r : ℕ, u^12 ≤ r → r < u^60 → growth X e (r+1) - growth X e r ≤ 1/10^6 →
    2 * growth X e r - growth X e (2*r) ≤
      2 * log (10*r : ℝ) + 11 * log (budget X e u r)

structure Scale (u : ℕ) : Prop where
  large : 10^10 ≤ u
  one : 1 ≤ log u
  small : (20000 * log u)^4 ≤ (u:ℝ)

namespace Scale
variable {u : ℕ} (h : Scale u)
include h

theorem pos : 0 < u := by have := h.large; omega

theorem big : (10:ℝ)^10 ≤ u := by exact_mod_cast h.large

theorem le_pow {a b : ℕ} (hab : a ≤ b) : u^a ≤ u^b :=
  Nat.pow_le_pow_right h.pos hab

theorem le_pow' {a b : ℕ} (hab : a ≤ b) : (u:ℝ)^a ≤ (u:ℝ)^b :=
  pow_le_pow_right₀ (by linarith [h.big] : 1 ≤ (u:ℝ)) hab

theorem self_le (k : ℕ) (hk : 1 ≤ k) : u ≤ u^k :=
  (pow_one u).symm.le.trans (h.le_pow hk)

theorem self_le' (k : ℕ) (hk : 1 ≤ k) : (u:ℝ) ≤ (u:ℝ)^k :=
  (pow_one _).symm.le.trans (h.le_pow' hk)

theorem log_small : 20000 * log u ≤ (u:ℝ) :=
  le_trans ((pow_one _).symm.le.trans
    (pow_le_pow_right₀ (by linarith [h.one] : 1 ≤ 20000 * log u) (by decide : 1 ≤ 4))) h.small

theorem big_log {r : ℕ} (hr : u^12 ≤ r) : 12 * log u ≤ log r := by
  have hp := h.pos
  have hlog := log_le_log (by positivity : (0:ℝ) < (u:ℝ)^12)
    (by exact_mod_cast hr : (u:ℝ)^12 ≤ (r:ℝ))
  rw [log_pow] at hlog
  norm_num at hlog
  exact hlog

theorem log_le {a : ℝ} (ha : 0 < a) (hb : a ≤ 10^10) : log a ≤ log u :=
  log_le_log ha (hb.trans h.big)

theorem inv_bound {k : ℕ} (hk : 1 ≤ k) : 1 / (u:ℝ)^k ≤ 1/10^8 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith [h.big]) (h.self_le' k hk)

theorem coarse (ht : VertexTransitive X) (hH : growth X e (u^60) ≤ (u:ℝ)^40)
    {r : ℕ} (hr : u^12 ≤ r) :
    2 * log (10*r : ℝ) + 11 * log (budget X e u r) ≤ 100 * (log r - log 2) := by
  have hp := h.pos
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hu : log 2 ≤ log u := h.log_le (by norm_num) (by norm_num)
  have hb : budget X e u r ≤ 40000 * (r:ℝ) * (u:ℝ)^40 := by
    apply max_le
    · apply le_trans (h.log_small.trans (h.self_le' 40 (by decide)))
      exact le_mul_of_one_le_left (by positivity)
        (by have : (1:ℝ) ≤ r := by exact_mod_cast rp
            linarith)
    have ha := (growth_mono X e (show 1 ≤ u^60 from le_trans h.pos (h.self_le 60 (by decide)))).trans hH
    apply (growth_degree ht e _).trans
    push_cast
    have hl : log 2 + growth X e 1 ≤ 2*(u:ℝ)^40 := by
      linarith [h.log_small,h.one,h.self_le' 40 (by decide)]
    calc
      _ ≤ 20000 * (r:ℝ) * (2 * (u:ℝ)^40) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  have hbpos : 0 < budget X e u r :=
    lt_of_lt_of_le (by linarith [h.one]) (le_max_left _ _)
  have he := log_le_log hbpos hb
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow] at he
  rw [log_mul (by norm_num) (by positivity)]
  norm_num at he
  linarith [h.log_le (a := 10) (by norm_num) (by norm_num),
    h.log_le (a := 40000) (by norm_num) (by norm_num), h.big_log hr,h.one]

theorem fine (hB : growth (undirected X) e (u^15) ≤ 20000 * log u)
    {r : ℕ} (hr : u^12 ≤ r) (hr' : r < u^14) :
    2 * log (10*r : ℝ) + 11 * log (budget X e u r) ≤ 5/2 * (log r - log 2) := by
  have hp := h.pos
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr'' : 20000*r ≤ u^15 := by
    rw [show u^15 = u*u^14 by ring]
    exact Nat.mul_le_mul (by have := h.large; omega) hr'.le
  have he : budget X e u r = 20000 * log u :=
    max_eq_left ((growth_mono _ _ hr'').trans hB)
  have hp' : 0 < 20000 * log u := by linarith [h.one]
  have ha := log_le_log (pow_pos hp' 4) h.small
  have ht : 2 * log 10 ≤ log u := by
    have h' := h.log_le (a := 10^2) (by norm_num) (by norm_num)
    rw [log_pow] at h'
    norm_num at h'
    exact h'
  have hz : 2 * log 2 ≤ log u := le_trans
    (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 10))
      (by norm_num)) ht
  rw [log_mul (by norm_num) (by positivity),he]
  rw [log_pow] at ha
  norm_num at ha
  linarith [h.big_log hr,h.one]

end Scale
end LinearCycles
