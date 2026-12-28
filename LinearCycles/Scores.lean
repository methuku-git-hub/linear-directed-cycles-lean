module

public import LinearCycles.Dominance

/-! Smoothing a cut of the centers at all original vertices. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

def normAt (A : Kernel V) (Z : Finset V) (B : ℝ) (v : V) := B * ∑ j ∈ Z, A v j
def probAt (K : Kernel V) (Z : Finset V) (B : ℝ) (v j : V) :=
  B * two K v j / normAt (two K) Z B v
def score (K : Kernel V) (Z : Finset V) (B : ℝ) (v : V) (S : Finset V) :=
  ∑ j ∈ S, probAt K Z B v j

theorem norm_bound (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (v : V) : |normAt (two K) Z B v - 1| ≤ τ^2 := by
  have h := c.rowA v
  have he : ∑ j, two K v j = 1 := (conv_stochastic hk hk).row v
  unfold Accurate at h; rwa [he] at h

theorem score_one (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hs : τ^2 < 1) (v : V) : score K Z B v Z = 1 := by
  have hn : 0 < normAt (two K) Z B v := by linarith [(abs_le.mp (norm_bound c hk v)).1]
  unfold score probAt
  rw [← sum_div,← Finset.mul_sum]
  exact div_self hn.ne'

theorem score_nonneg (hk : Stochastic X K) (hb : 0 < B)
    (Z : Finset V) (v j : V) : 0 ≤ probAt K Z B v j := by
  have h : Stochastic X (two K) := conv_stochastic hk hk
  exact div_nonneg (mul_nonneg hb.le (h.nonneg _ _))
    (mul_nonneg hb.le (sum_nonneg fun _ _ => h.nonneg _ _))

theorem score_range (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hb : 0 < B) (hs : τ^2 < 1) (v : V) {S : Finset V} (hS : S ⊆ Z) :
    0 ≤ score K Z B v S ∧ score K Z B v S ≤ 1 :=
  ⟨sum_nonneg fun _ _ => score_nonneg hk hb _ _ _,
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => score_nonneg hk hb _ _ _)).trans_eq
      (score_one c hk hs v)⟩

theorem score_approx (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hb : 0 < B) (hs : τ^2 < 1) (v : V) {S : Finset V} (hS : S ⊆ Z) :
    |score K Z B v S - normAt (two K) S B v| ≤ τ^2 := by
  have hn : 0 < normAt (two K) Z B v := by linarith [(abs_le.mp (norm_bound c hk v)).1]
  have he : score K Z B v S * normAt (two K) Z B v = normAt (two K) S B v := by
    unfold score probAt
    rw [← sum_div,← Finset.mul_sum,div_mul_cancel₀ _ hn.ne']
    rfl
  obtain ⟨h₀,h₁⟩ := score_range c hk hb hs v hS
  rw [abs_sub_comm,← he,← mul_sub_one,abs_mul,abs_of_nonneg h₀]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (norm_bound c hk v)

theorem score_adj (c : Centers K D τ B T R X Z) (hk : Stochastic X K)
    (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4)
    {v w : V} (h : X v w) {S : Finset V} (hS : S ⊆ Z) :
    |score K Z B v S - score K Z B w S| ≤ 1/100 := by
  have hτ : τ^2 < 1 := by nlinarith
  have he : |normAt (two K) S B v - normAt (two K) S B w| ≤ 1/10^4 + τ^2 := by
    unfold normAt
    rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg hb.le]
    have hd := (abs_le.mp (c.variation v w h)).2
    have hv := hvar v w h
    unfold variation at hv
    refine le_trans (mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg hS
        (fun _ _ _ => abs_nonneg _))) hb.le) ?_
    linarith
  have h₁ := abs_le.mp (score_approx c hk hb hτ v hS)
  have h₂ := abs_le.mp (score_approx c hk hb hτ w hS)
  have h₃ := abs_le.mp he
  have h₄ : τ^2 ≤ 1/10^6 := by nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end LinearCycles.Kernel
end
