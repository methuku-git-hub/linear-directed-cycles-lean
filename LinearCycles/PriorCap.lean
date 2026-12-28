module

public import LinearCycles.OnePiece
public import LinearCycles.LossBounds

/-! Direct provisional maximum-entry bound and the consequent absence
of terminal loss at sufficiently short lengths. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {X : Digraph V} {e : V} {ρ ε : ℝ}

omit [Fintype V] in
theorem sigma_one (ht : ∀ x, x.length = 1 → D.test x = 1) : D.sigma 1 = 1 := by
  rw [sigma,total,← avg_const D.law 1 1]
  refine avg_congr _ fun x hx => ?_
  rw [weight_factor _ (by omega),D.strict_one hx,ht x hx,mul_one]

variable {D} (hf : D.Framed X e) (hm : D.RawCap ρ) (hr : 0 ≤ ρ)
    (hs : ∀ x, x.length = 1 → D.early x = 1)
    (h₁ : ∀ x, x.length = 1 → D.test x = 1)
include hf hm hr hs h₁

omit [Fintype V] in
theorem prior_cap (hn : 0 < n) (hp : 0 < D.provisional n) (he : ε ≤ 1/2)
    (hj : ∀ k, 0 < k → k < n → (1-ε)*D.sigma k * D.sigma (n-k) ≤ D.provisional n)
    (v : V) : D.observed D.test n v ≤ 2*ρ := by
  cases n with
  | zero => omega
  | succ k =>
    by_cases hk : k = 0
    · subst k; exact (first_cap hs hm v).trans (by linarith)
    have hu := hj k (by omega) (by omega)
    rw [Nat.add_sub_cancel_left,D.sigma_one h₁,mul_one] at hu
    have hv : 0 ≤ D.sigma k := total_nonneg _ D.test_unit _
    have hb : D.sigma k ≤ 2*D.provisional (k+1) := by
      linarith [mul_le_mul_of_nonneg_right he hv]
    apply (div_le_iff₀ hp).mpr
    refine (last_cap hm hf v k (by omega)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hb hr]

theorem zero_debit (ht : ∀ x, 0 ≤ D.tax x)
    (hn : 0 < n) (hp : 0 < D.provisional n) (he : ε ≤ 1/2)
    (hj : ∀ k, 0 < k → k < n → (1-ε)*D.sigma k * D.sigma (n-k) ≤ D.provisional n)
    (hc : 2*ρ ≤ exp (-(D.score n + 1))) :
    D.debit hp = 0 := by
  apply loss_small (fun x => ht _)
  intro v
  rw [D.observed_eq]
  exact (prior_cap hf hm hr hs h₁ hn hp he hj v).trans hc

theorem degree_limit (ht : ∀ x, 0 ≤ D.tax x)
    (hn : 0 < n) (hp : 0 < D.provisional n) (he : ε ≤ 1/2)
    (hj : ∀ k, 0 < k → k < n → (1-ε)*D.sigma k * D.sigma (n-k) ≤ D.provisional n)
    {d : ℝ} (hd : 0 < d) (hc : ρ ≤ 2/d) (hl : 0 < D.debit hp) :
    log d < log 4 + D.score n + 1 := by
  refine loss_degree hd (fun x => ht _) ?_ hl
  intro v
  rw [D.observed_eq]
  exact (prior_cap hf hm hr hs h₁ hn hp he hj v).trans (by linarith [show 4/d = 2*(2/d) by ring])

end LinearCycles.Intervals.Model
end
