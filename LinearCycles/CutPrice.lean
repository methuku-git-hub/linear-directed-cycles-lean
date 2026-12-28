module

public import LinearCycles.CutKernel
public import LinearCycles.PairOrbit

/-! Uniform domination by the sum of the corresponding unweighted kernels.
The final possible index has weight one, so normalization costs nothing here. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Cuts

variable (P : Law T) (Y : T → ℕ → ℝ) (I : ℕ → T → V) (J : T → V)
variable {l : ℕ} {d t : ℝ}

theorem normalizer_ge (l : ℕ) (d : ℝ) : 1 ≤ Z P Y l d := by
  rw [← wbar_sum]
  have hh : wbar P Y l d l = 1 := by
    rw [wbar,← P.mean_const 1]
    exact P.congr fun x _ => by simp [W,Cuts.weight,suffix_last]
  exact hh.symm.trans_le (single_le_sum (f := wbar P Y l d)
    (fun _ _ => (wbar_pos _ _ _ _ _).le) (mem_range.mpr (Nat.lt_succ_self l)))

theorem joint_le (hd : 0 < d) (z : Fin (l+1) × T) :
    (joint P Y l d).mass z ≤ P.mass z.2 :=
  (joint_upper P Y hd z).trans (div_le_self (P.nonneg _) (normalizer_ge _ _ _ _))

theorem cut_le (hd : 0 < d) (a b : V) (h : ∀ i ≤ l, stationary X P (I i) J a b ≤ t) :
    cutKernel P Y I J l d X a b ≤ ((l+1:ℕ):ℝ)*t := by
  rw [cutKernel,pair_average,Law.mean,Fintype.sum_prod_type]
  refine le_trans (b := ∑ _ : Fin (l+1), t) (sum_le_sum fun i _ => ?_) (by simp)
  refine le_trans ?_ (h i.val (Nat.le_of_lt_succ i.isLt))
  rw [pair_average,Law.mean]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (joint_le P Y hd (i,z)) (pair_nonneg _ _ _ _ _)

end LinearCycles.Pieces
end
