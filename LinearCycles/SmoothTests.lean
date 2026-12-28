module

public import LinearCycles.SumTests

/-! Reduction of the smoothing claim to bounds for forward and reverse
products under the original law and explicit comparisons among the scales. -/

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
variable [Nonempty V] (start mid : ℕ → A → V) (last : A → V)
  {M D : ℕ → ℕ → Kernel V}

theorem test_smooth (ht : VertexTransitive X) (hq : q ∈ domain (Edge X))
    (hd : 0 < d) (hc : 0 ≤ c) (hu : n+u = L+1) (hp : 0 < u)
    (hK : Sym X K) (hcut : AtCut P (scores F c) start last L d K)
    (hM : ∀ i k, Stochastic X (M i k)) (hD : ∀ i k, Stochastic X (D i k))
    (hf : ∀ i < n, ForwardBound P (observe start mid last i) (lazyStep X q) u
      (fun x => F x i - F x (i+u)) a)
    (hr : ∀ i < n, ReverseBound P (observe start mid last i) (lazyStep X q) u b)
    (hm : ∀ i < n, ∀ k < u, Snapshot
      (push (weighted P (scores F c) L d i) (observe start mid last i k))
      (lazyStep X q) (M i k) (D i k))
    (hab : 0 ≤ a+b)
    (h₃ : (a+b) + 2*(1+log ((L+1:ℝ)/Z P (scores F c) L d)) + c*u ≤ 1/10^21 * u)
    (h₄ : d ≤ 1/10^21 * Z P (scores F c) L d)
    (T : ℝ) (hR : 0 ≤ R)
    (h₅ : L * P.prob (fun x => ¬good (scores F c) L R T x) ≤ 1)
    (h₆ : (u:ℝ) ≤ 1/10^10 * Z P (scores F c) L d) (h₇ : u*R ≤ 1/10^10 * d) :
    average X q K ≤ 1/10^6 := by
  let Y := scores F c
  have hv := shift_small P Y hd hR T h₅ h₆ h₇
  have ha := avg_shift P Y start last ht hq hd hu hp hK hcut (M := M)
    (fun i k => (hM i k).inv) (fun i hi k hk => snapshot_records (hm i hi k hk))
  have he := small_tests P F (W := fun i => ∑ k ∈ range u, average X q (M i k))
    hd hc hu hab (fun i hi =>
      two_tests ht hq hd (hM i) (hD i) (hf i hi) (hr i hi) (hm i hi) (by norm_num)) h₃ h₄
  refine sufficient hp (Z_pos P Y L d) le_rfl hv ?_
  refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/10^9)).trans ?_
  rw [mul_add]
  exact add_le_add he le_rfl

end LinearCycles.Cuts
end
