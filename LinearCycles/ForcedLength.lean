module

public import LinearCycles.PriorTags
public import LinearCycles.StopRows

/-! A genuine probability distribution on the candidate lengths. If no
previous hazard was one, the bound on the tag mean forces the last hazard to one. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {X : Digraph V} {e : V} {ε ρ : ℝ} {N u : ℕ} {r s : ℕ → ℝ}
variable {α : ℝ} {tag : A → ℕ}

theorem small_tail (hn : 20*(Fintype.card V:ℝ) ≤ α*N) :
    Fintype.card V * exp (-(α*N/2)) ≤ 1/10 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (α*N/2)]

variable {D} (h : D.Ready X e ε ρ N u r s)
include h

theorem Ready.forced_last (ha : 0 < α) (hv : 20*(Fintype.card V:ℝ) ≤ α*N)
    (ht : D.tax = taxSum tag) (hm : 160*rawMean D.law tag ≤ α)
    (hf : α*N ≤ D.score N) (hn : 2 ≤ N) (hs : s N ≤ 4/5) :
    ∃ i < N, D.risk s i = 1 := by
  cases N with
  | zero => omega
  | succ m =>
    refine stop_exists (by omega) ?_
    rw [Nat.add_sub_cancel]
    intro hy
    obtain ⟨hb,hp,hj⟩ := h.advance le_rfl hy
    rw [risk,dite_eq_left hp]
    apply hazard_one (h.chance _).1
    refine hs.trans ?_
    have hb' : 0 < α*((m+1:ℕ):ℝ)/2 := by positivity
    have hu := prior_mean h.one hb h.budget.small hn hj hp ht
    refine forced (fun x => h.tax _) hb' (by linarith : α*((m+1:ℕ):ℝ)/2 +
      α*((m+1:ℕ):ℝ)/2 ≤ D.score (m+1)) (small_tail hv) ?_
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (m+1))]

theorem Ready.order_square (ha : 0 < α) (hv : 20 ≤ α*Fintype.card V)
    (ht : D.tax = taxSum tag) (hm : 160*rawMean D.law tag ≤ α)
    (hf : α*N ≤ D.score N) (hn : 2 ≤ N) (hs : s N ≤ 4/5)
    (hN : N = (Fintype.card V)^2) : ∑ i : Fin N, stop (D.risk s) i.val = 1 := by
  have he : 20*(Fintype.card V:ℝ) ≤ α*N := by
    rw [hN,Nat.cast_pow]
    linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  obtain ⟨i,hi,he⟩ := h.forced_last ha he ht hm hf hn hs
  exact terminal_norm _ hi he

end LinearCycles.Intervals.Model
end
