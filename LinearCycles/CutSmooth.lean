module

public import LinearCycles.CutScoreBound

/-! A finite smoothing criterion with all constants and error terms
on the input side. The two references can be chosen separately at each cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Kernel Subdivision DirectedCycles
variable {V : Type} [Fintype V] {X : Digraph V} {K H : Kernel V} {q : Edge X → ℝ}
variable {A : Type} [Fintype A] (P : Law A) (F : A → ℕ → ℝ)
  {n u : ℕ} {Q R' : ℕ → Law A}
open Info
variable [Nonempty V] (start mid : ℕ → A → V) (last : A → V)
  {M D : ℕ → ℕ → Kernel V} {a b : ℝ}

theorem abs_cont_of_bound {H : Law A} {f : A → ℝ}
    (hb : ∀ x, P.mass x ≠ 0 → P.mass x ≤ f x * H.mass x)
    (Y : A → ℕ → ℝ) (L : ℕ) (d : ℝ) (i : ℕ) : AC (weighted P Y L d i).mass H.mass := by
  intro x hx he
  have hv := weighted_support P Y L d i x hx
  have hh := hb x hv
  rw [he,mul_zero] at hh
  exact hv (le_antisymm hh (P.nonneg x))

theorem cut_smooth (ht : VertexTransitive X) (hq : q ∈ domain (Edge X))
    (hd : 0 < d) (hc : 0 ≤ c) (hu : n+u = L+1) (hp : 0 < u)
    (hK : Sym X K) (hcut : AtCut P (scores F c) start last L d K)
    (hM : ∀ i k, Stochastic X (M i k)) (hD : ∀ i k, Stochastic X (D i k))
    (hf : ∀ i < n, Forward (Q i) (lazyStep X q) (range u) (observe start mid last i))
    (hr : ∀ i < n, Backward (R' i) (lazyStep X q) (range u) (observe start mid last i))
    (hm : ∀ i < n, ∀ k < u, Snapshot
      (push (weighted P (scores F c) L d i) (observe start mid last i k))
      (lazyStep X q) (M i k) (D i k))
    (hab : 0 ≤ a+b)
    (h₁ : ∀ i < n, ∀ x, P.mass x ≠ 0 →
      P.mass x ≤ exp (a + (F x i - F x (i+u))) * (Q i).mass x)
    (h₂ : ∀ i < n, ∀ x, P.mass x ≠ 0 → P.mass x ≤ exp b * (R' i).mass x)
    (h₃ : (a+b) + 2*(1+log ((L+1:ℝ)/Z P (scores F c) L d)) + c*u ≤ 1/10^21 * u)
    (h₄ : d ≤ 1/10^21 * Z P (scores F c) L d)
    (T : ℝ) (hR : 0 ≤ R)
    (h₅ : L * P.prob (fun x => ¬good (scores F c) L R T x) ≤ 1)
    (h₆ : (u:ℝ) ≤ 1/10^10 * Z P (scores F c) L d) (h₇ : u*R ≤ 1/10^10 * d) :
    average X q K ≤ 1/10^6 := by
  let Y := scores F c
  have he := entropy_small P F (Q := Q) (R' := R') hd hc hu hab
    (fun i hi => score_bound P Y L hd i _ _ a b (fun x => F x i - F x (i+u))
      (h₁ i hi) (h₂ i hi)) h₃ h₄
  have hv := shift_small P Y hd hR T h₅ h₆ h₇
  refine sufficient hp (Z_pos P Y L d) he hv ?_
  refine block_smooth P Y start last mid ht hq hd hu hp (by norm_num) hK hcut hM hD hf hr ?_ ?_ hm
  · intro i hi
    exact abs_cont_of_bound P (f := fun x => exp (a+(F x i-F x (i+u)))) (h₁ i hi) _ _ _ _
  intro i hi
  exact abs_cont_of_bound P (f := fun _ => exp b) (h₂ i hi) _ _ _ _

end LinearCycles.Cuts
end
