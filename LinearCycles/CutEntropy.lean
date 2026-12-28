module

public import LinearCycles.BlockSmooth

/-! Controlling the mean divergence of the weighted cuts. The
normalization logarithms and the change of the information score are
paid only after summing over positions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {A : Type} [Fintype A] (P : Law A) (F : A → ℕ → ℝ)
  {n u : ℕ} {Q R' : ℕ → Law A}
open Info

def scores (c : ℝ) (x : A) := tilt (F x) c

theorem score_budget (hd : 0 < d) (hc : 0 ≤ c) (hu : n+u = L+1) :
    let Y := scores F c
    (∑ i ∈ range n, wbar P Y L d i *
      (weighted P Y L d i).mean (fun x => F x i - F x (i+u))) ≤
      d*u + c*u * Z P Y L d := by
  let Y := scores F c
  have hh := P.mono (fun x => sum_tilt (F x) c hd hu.le)
  rw [P.sum,P.plus,P.mean_const,P.scale,P.sum] at hh
  dsimp only
  simp_rw [weighted_mean]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (wbar_mono P Y L d (n := n) (by omega)) (by positivity)))

theorem information_budget (hd : 0 < d) (hc : 0 ≤ c) (hu : n+u = L+1) (hR : 0 ≤ R)
    (hb : ∀ i < n,
      let Y := scores F c
      let H := weighted P Y L d i
      cost H.mass (Q i).mass + cost H.mass (R' i).mass ≤
        R + 2 * log (1 / wbar P Y L d i) + H.mean (fun x => F x i - F x (i+u))) :
    let Y := scores F c
    let z := Z P Y L d
    totalInfo P Y Q R' L d n ≤
      z * (R + 2*(1+log ((L+1:ℝ)/z)) + c*u) + d*u := by
  let Y := scores F c
  have hn : n ≤ L+1 := by omega
  have he := sum_le_sum (s := range n) fun i hi =>
    mul_le_mul_of_nonneg_left (hb i (mem_range.mp hi)) (wbar_pos P Y L d i).le
  dsimp only at he ⊢
  conv_rhs at he =>
    arg 2
    ext i
    rw [mul_add,mul_add,mul_left_comm _ 2]
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at he
  refine he.trans ?_
  have ha := mul_le_mul_of_nonneg_right (wbar_mono P Y L d hn) hR
  have hl := log_weights P Y hn hd
  have hs := score_budget P F hd hc hu
  dsimp only at hs
  unfold Y at *
  linarith

end LinearCycles.Cuts
end
