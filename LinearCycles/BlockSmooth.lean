module

public import LinearCycles.ShiftedCost

/-! Sum both entropy comparisons over the cut positions and use
the signed shift estimates. The total divergence still refers to the
reweighted trajectories, with no omitted endpoints. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Kernel Subdivision DirectedCycles
variable {V : Type} [Fintype V] {X : Digraph V} {K H : Kernel V} {q : Edge X → ℝ}
variable {A : Type} [Fintype A] (P : Law A) (Y : A → ℕ → ℝ)
  {n u k : ℕ}
variable (start : ℕ → A → V) (last : A → V)
  {M : ℕ → ℕ → Kernel V}
open Info
variable [Nonempty V] (mid : ℕ → A → V)
  {D : ℕ → ℕ → Kernel V} {Q R' : ℕ → Law A} {η : ℝ}

def observe (start mid : ℕ → A → V) (last : A → V) (i k : ℕ) (x : A) : Observation V :=
  (start (i+k) x,mid (i+k) x,last x)

def totalInfo (Q R : ℕ → Law A) (L : ℕ) (d : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, wbar P Y L d i *
    (cost (weighted P Y L d i).mass (Q i).mass + cost (weighted P Y L d i).mass (R i).mass)

omit [Nonempty V] in
theorem avg_shift (ht : VertexTransitive X) (hq : q ∈ domain (Edge X))
    (hd : 0 < d) (hu : n+u = L+1) (hp : 0 < u)
    (hK : Sym X K) (hc : AtCut P Y start last L d K)
    (hM : ∀ i k, Sym X (M i k))
    (h : ∀ i < n, ∀ k < u, Records (weighted P Y L d i) (start (i+k)) last (M i k)) :
    u * (Z P Y L d * average X q K) ≤
      (∑ i ∈ range n, wbar P Y L d i * ∑ k ∈ range u, average X q (M i k)) +
        u * (2 * (u * (3 + P.mean (expense Y L d)))) := by
  have he := sum_le_sum (s := range u) fun k hk =>
    shift_kernel P Y start last ht hq hd hu hp (mem_range.mp hk).le hK hc
      (M := M) (fun i _ => hM i k) (fun i hi => h i hi k (mem_range.mp hk))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,sum_comm] at he
  simp_rw [← Finset.mul_sum] at he
  exact he

theorem block_smooth (ht : VertexTransitive X) (hq : q ∈ domain (Edge X))
    (hd : 0 < d) (hu : n+u = L+1) (hp : 0 < u) (hη : 0 ≤ η)
    (hK : Sym X K) (hc : AtCut P Y start last L d K)
    (hM : ∀ i k, Stochastic X (M i k)) (hD : ∀ i k, Stochastic X (D i k))
    (hf : ∀ i < n, Forward (Q i) (lazyStep X q) (range u) (observe start mid last i))
    (hr : ∀ i < n, Backward (R' i) (lazyStep X q) (range u) (observe start mid last i))
    (ha : ∀ i < n, AC (weighted P Y L d i).mass (Q i).mass)
    (hb : ∀ i < n, AC (weighted P Y L d i).mass (R' i).mass)
    (hm : ∀ i < n, ∀ k < u, Snapshot (push (weighted P Y L d i) (observe start mid last i k))
      (lazyStep X q) (M i k) (D i k)) :
    η * (u * (Z P Y L d * average X q K)) ≤
      2 * (totalInfo P Y Q R' L d n + Z P Y L d * (u * (2*η^2))) +
        η * (u * (2 * (u * (3 + P.mean (expense Y L d))))) := by
  have hv := avg_shift P Y start last ht hq hd hu hp hK hc (M := M)
    (fun i k => (hM i k).inv) (fun i hi k hk => snapshot_records (hm i hi k hk))
  refine (mul_le_mul_of_nonneg_left hv hη).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  have he := sum_le_sum (s := range n) fun i hi =>
    mul_le_mul_of_nonneg_left
      (two_sided ht hq (hM i) (hD i) (hf i (mem_range.mp hi)) (hr i (mem_range.mp hi))
        (ha i (mem_range.mp hi)) (hb i (mem_range.mp hi))
        (fun k hk => hm i (mem_range.mp hi) k (mem_range.mp hk)) hη)
      (wbar_pos P Y L d i).le
  simp only [card_range,mul_left_comm (wbar _ _ _ _ _) η,
    mul_left_comm (wbar _ _ _ _ _) 2,mul_add,sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul] at he
  have hh := mul_le_mul_of_nonneg_right (wbar_mono P Y L d (n := n) (by omega))
    (by positivity : 0 ≤ (u:ℝ) * (2*η^2))
  unfold totalInfo
  simp only [mul_add,sum_add_distrib]
  linarith

end LinearCycles.Cuts
end
