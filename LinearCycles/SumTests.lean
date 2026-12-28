module

public import LinearCycles.Precision
public import LinearCycles.TwoTests

/-! Sum direct moment bounds over adjacent cuts. The score differences
telescope with an error controlled by the weight of the last few positions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Kernel Subdivision DirectedCycles Info
variable {V : Type} [Fintype V] {X : Digraph V} {K : Kernel V} {q : Edge X → ℝ}
variable {A : Type} [Fintype A] (P : Law A) (F : A → ℕ → ℝ)
  {n u : ℕ} {a b η : ℝ}

theorem sum_tests {W : ℕ → ℝ} (hd : 0 < d) (hc : 0 ≤ c) (hu : n+u = L+1)
    (hR : 0 ≤ R)
    (hb : ∀ i < n, let Y := scores F c
      η * W i ≤ 2*(R + 2*log (1/wbar P Y L d i) +
        (weighted P Y L d i).mean (fun x => F x i - F x (i+u)) + u*(2*η^2))) :
    let Y := scores F c
    let z := Z P Y L d
    η * (∑ i ∈ range n, wbar P Y L d i * W i) ≤
      2*(z*(R + 2*(1+log ((L+1:ℝ)/z)) + c*u) + d*u + z*(u*(2*η^2))) := by
  let Y := scores F c
  have hn : n ≤ L+1 := by omega
  have he := sum_le_sum (s := range n) fun i hi =>
    mul_le_mul_of_nonneg_left (hb i (mem_range.mp hi)) (wbar_pos P Y L d i).le
  dsimp only at he ⊢
  conv_rhs at he =>
    arg 2
    ext i
    rw [mul_left_comm _ 2]
    arg 2
    rw [mul_add (wbar _ _ _ _ _),mul_add (wbar _ _ _ _ _),mul_add (wbar _ _ _ _ _),
        mul_left_comm (wbar _ _ _ _ _) 2]
  simp_rw [mul_left_comm (wbar _ _ _ _ _) η] at he
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul] at he
  refine he.trans ?_
  have ha := mul_le_mul_of_nonneg_right (wbar_mono P Y L d hn) hR
  have ht := mul_le_mul_of_nonneg_right (wbar_mono P Y L d hn)
    (by positivity : 0 ≤ u*(2*η^2))
  have hl := log_weights P Y hn hd
  have hs := score_budget P F hd hc hu
  dsimp only at hs
  unfold Y at *
  linarith

theorem small_tests {W : ℕ → ℝ} (hd : 0 < d) (hc : 0 ≤ c) (hu : n+u = L+1)
    (hR : 0 ≤ R)
    (hb : ∀ i < n, let Y := scores F c
      1/10^9 * W i ≤ 2*(R + 2*log (1/wbar P Y L d i) +
        (weighted P Y L d i).mean (fun x => F x i - F x (i+u)) + u*(2*(1/10^9)^2)))
    (h₁ : R + 2*(1+log ((L+1:ℝ)/Z P (scores F c) L d)) + c*u ≤ 1/10^21 * u)
    (h₂ : d ≤ 1/10^21 * Z P (scores F c) L d) :
    let Y := scores F c
    let z := Z P Y L d
    1/10^9 * (∑ i ∈ range n, wbar P Y L d i * W i) ≤
      2*(1/10^20*(u*z) + z*(u*(2*(1/10^9)^2))) := by
  have hz := Z_pos P (scores F c) L d
  refine (sum_tests P F hd hc hu hR hb).trans ?_
  linarith [mul_le_mul_of_nonneg_left h₁ hz.le,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg u),
    show 0 ≤ u * Z P (scores F c) L d by positivity]

end LinearCycles.Cuts
end
