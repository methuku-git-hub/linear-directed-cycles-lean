module

public import LinearCycles.FutureScores

/-! A uniform transfer estimate for the mass of failed predecessor tests under the split reference, evaluated at futures from the terminal law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Intervals Intervals.Model
variable {A : Type} {Y : List A → ℕ → ℝ} {h T k : ℕ} {b : ℝ}
variable {V : Type} [Fintype A] [Fintype V] {n : ℕ} {c₀ : ℝ}

theorem record_sum (P : Law (Fin n → A)) (Y : List A → ℕ → ℝ) (k L : ℕ) (b : ℝ)
    (hh : 0 < h) (ht : 0 < T) (hd : 0 < d) :
    (∑ i ∈ range (L+1), P.mean (recorded k (W Y L d) (missing Y h T b) i)) ≤
      ((L/T+1:ℕ):ℝ)*h+((L:ℝ)+1)*exp (-(b/d)) := by
  rw [← P.sum _ (fun z i => recorded k (W Y L d) (missing Y h T b) i z)]
  exact (P.mono (g := fun _ => _) (fun z =>
    prior_cost (Y ((List.ofFn z).take k)) L b hh ht hd)).trans_eq (P.mean_const _)

def priceOfPrior (L h T : ℕ) (b d c₀ : ℝ) :=
  4 * (((L/T+1:ℕ):ℝ)*h+((L:ℝ)+1)*exp (-(b/d)) + T*log c₀)

variable (D : Model A V)

omit [Fintype V] in
theorem past_transfer (hd : 0 < d) (hh : 0 < h) (ht : 0 < T)
    (hY : ReadsRight Y) (hl : L+1 < k) (hk : k ≤ n) (hr : 0 < D.removed n)
    (hc : 0 < c₀) (hp : D.referenceMass n k ≤ c₀*D.removed n) (b : ℝ) :
    (∑ i ∈ range (L+1), (D.terminalLaw n).mean
      (D.predicted k (W Y L d) (missing Y h T b) i)) ≤ priceOfPrior L h T b d c₀ := by
  have hm := D.reference_pos hr (by omega : 0 < k) hk
  have hu := D.reference_comparison hm hk
    (fun i hi => by have := mem_range.mp hi; omega) (hY.adapted L h T b hd)
  have hv := hu.transfer ht hc (D.reference_dominates hr (by omega) hk hm hp)
  exact hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (record_sum _ Y k L b hh ht hd) _) (by norm_num))

end LinearCycles.Cuts
end
