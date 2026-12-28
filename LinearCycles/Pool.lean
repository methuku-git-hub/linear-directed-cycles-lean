module

public import LinearCycles.Probe

/-! Linear averaging of stationary tests over an arbitrary initial
segment of cut indices. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Kernel Subdivision DirectedCycles
variable {V : Type} [Fintype V] {X : Digraph V} {K H : Kernel V} {q : Edge X → ℝ}
variable {n : ℕ} {M : ℕ → Kernel V} {a : ℕ → ℝ}

def pool (n : ℕ) (a : ℕ → ℝ) (M : ℕ → Kernel V) :=
  blend (fun i : Fin n => a i) (fun i => M i)

theorem probe_pool (n : ℕ) (a : ℕ → ℝ) (M : ℕ → Kernel V) (f : Kernel V) :
    probe (pool n a M) f = ∑ i ∈ range n, a i * probe (M i) f := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [probe,pool,blend,Finset.sum_mul,← mul_div_assoc,← sum_div]
  congr 1
  simp only [Finset.mul_sum,mul_assoc]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

omit [Fintype V] in
theorem pool_sym (n : ℕ) (a : ℕ → ℝ) (h : ∀ i < n, Sym X (M i)) :
    Sym X (pool n a M) := by
  intro g x y
  unfold pool blend
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (a i.val * ·) (h i.val i.isLt g x y)

theorem pool_cost (n : ℕ) (M : ℕ → Kernel V)
    (hw : ∀ i, 0 ≤ a i) (hq : q ∈ domain (Edge X)) :
    average X q (pool n a M) ≤ ∑ i ∈ range n, a i * average X q (M i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact blend_cost _ (fun i => hw i) hq

theorem scalar_cost (K : Kernel V) (hR : 0 ≤ R) (q : Edge X → ℝ) :
    average X q (fun a b => R * K a b) = R * average X q K := by
  simp only [average,variation,← mul_sub,abs_mul,abs_of_nonneg hR,← Finset.mul_sum]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem scalar_probe (K f : Kernel V) (R : ℝ) :
    probe (fun a b => R * K a b) f = R * probe K f := by
  simp only [probe,mul_assoc,← Finset.mul_sum,mul_div_assoc]

end LinearCycles.Cuts
end
