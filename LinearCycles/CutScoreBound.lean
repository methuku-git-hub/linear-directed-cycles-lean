module

public import LinearCycles.Precision

/-! A pointwise density comparison for an unweighted trajectory
pays the entropy bill for that index after the cut bias. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {A : Type} [Fintype A] (P : Law A) (F : A → ℕ → ℝ)
  {n u : ℕ} {Q R' : ℕ → Law A}
open Info

theorem weighted_support (Y : A → ℕ → ℝ) (L : ℕ) (d : ℝ) (i : ℕ) :
    AC (weighted P Y L d i).mass P.mass := by
  intro x hx he
  simp [weighted,he] at hx

theorem law_density (Y : A → ℕ → ℝ) (L : ℕ) (hd : 0 < d) (i : ℕ)
    {Q : Law A} {g : A → ℝ} (h : ∀ x, P.mass x ≠ 0 → P.mass x ≤ exp (g x) * Q.mass x) :
    cost (weighted P Y L d i).mass Q.mass ≤
      (weighted P Y L d i).mean g + log (1 / wbar P Y L d i) := by
  let w := wbar P Y L d i
  let H := weighted P Y L d i
  have hw : 0 < w := wbar_pos P Y L d i
  have he := weighted_support P Y L d i
  have hs : AC H.mass Q.mass := by
    intro x hx hn
    have ht := h x (he x hx)
    rw [hn,mul_zero] at ht
    exact he x hx (le_antisymm ht (P.nonneg x))
  have hg (x : A) (hx : H.mass x ≠ 0) :
      H.mass x ≤ exp (g x + log (1/w)) * Q.mass x := by
    rw [exp_add,exp_log (by positivity)]
    have hv : W Y L d i x ≤ 1 := weight_le _ _ _ hd
    change P.mass x * W Y L d i x / w ≤ _
    refine (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (P.nonneg x) hv).trans
      (h x (he x hx))) hw.le).trans_eq ?_
    ring
  have hh := score_upper (g := fun x => g x + log (1/w)) H Q hs hg
  rw [H.plus,H.mean_const] at hh
  exact hh

theorem score_bound (Y : A → ℕ → ℝ) (L : ℕ) (hd : 0 < d) (i : ℕ)
    (Q R : Law A) (a b : ℝ) (f : A → ℝ)
    (h₁ : ∀ x, P.mass x ≠ 0 → P.mass x ≤ exp (a + f x) * Q.mass x)
    (h₂ : ∀ x, P.mass x ≠ 0 → P.mass x ≤ exp b * R.mass x) :
    let H := weighted P Y L d i
    cost H.mass Q.mass + cost H.mass R.mass ≤
      (a+b) + 2*log (1 / wbar P Y L d i) + H.mean f := by
  have hf := law_density P Y L hd i (g := fun x => a + f x) h₁
  have hr := law_density P Y L hd i (g := fun _ => b) h₂
  rw [Law.plus,Law.mean_const] at hf
  rw [Law.mean_const] at hr
  dsimp only
  linarith

end LinearCycles.Cuts
end
