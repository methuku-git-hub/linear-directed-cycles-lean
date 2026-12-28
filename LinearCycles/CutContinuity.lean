module

public import LinearCycles.CutLaw
public import LinearCycles.StopContinuous

/-! At a fixed orbit parameter the suffix scores need to vary
continuously only on trajectories of positive mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Filter Topology Restriction
variable {B A : Type} [TopologicalSpace B] [Fintype A] {s : Set B} {w : B}

theorem bounded_factor {f g : B → ℝ} (hf : ContinuousWithinAt f s w)
    (hg : ∀ q, 0 ≤ g q ∧ g q ≤ 1) (hc : f w ≠ 0 → ContinuousWithinAt g s w) :
    ContinuousWithinAt (fun q => f q * g q) s w := by
  by_cases he : f w = 0
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with v hv
    rw [he,zero_mul,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (hg v).1]
    rw [he,Real.dist_eq,sub_zero] at hv
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg v).2).trans_lt hv
  exact hf.mul (hc he)

theorem suffix_cont {f : B → ℕ → ℝ} (hi : i ≤ L)
    (hh : ∀ k ≤ L, ContinuousWithinAt (fun q => f q k) s w) :
    ContinuousWithinAt (fun q => suffixMin (f q) L i) s w := by
  simp only [suffixMin,dite_eq_left hi]
  have hn : (Icc i L).Nonempty := ⟨i,mem_Icc.mpr ⟨le_rfl,hi⟩⟩
  have he := ContinuousWithinAt.finset_inf' (f := fun k q => f q k) hn
    (fun k hk => hh _ (mem_Icc.mp hk).2)
  have eq : (fun q => (Icc i L).inf' hn (f q)) =
      (Icc i L).inf' hn (fun k q => f q k) := by
    funext q
    rw [Finset.inf'_apply]
  rw [eq]
  exact he

variable {P : B → Law A} {Y : B → A → ℕ → ℝ} (hd : 0 < d)
  (hp : ∀ z, ContinuousWithinAt (fun q => (P q).mass z) s w)
  (hy : ∀ z, (P w).mass z ≠ 0 → ∀ i ≤ L, ContinuousWithinAt (fun q => Y q z i) s w)
include hd hp hy

theorem tilted_cont (z : A) (hi : i ≤ L) :
    ContinuousWithinAt (fun q => (P q).mass z * W (Y q) L d i z) s w := by
  apply bounded_factor (hp z) (fun _ => ⟨(weight_pos _ _ _ _).le,weight_le _ _ _ hd⟩)
  intro hz
  exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
    (((suffix_cont hi (hy z hz)).sub (hy z hz i hi)).div_const d)

theorem normalizer_cont :
    ContinuousWithinAt (fun q => Z (P q) (Y q) L d) s w := by
  simp only [← wbar_sum,wbar,Law.mean]
  exact continuousWithinAt_finsetSum _ fun i hi => continuousWithinAt_finsetSum _ fun z _ =>
    tilted_cont hd hp hy z (Nat.le_of_lt_succ (mem_range.mp hi))

theorem joint_cont (z : Fin (L+1) × A) :
    ContinuousWithinAt (fun q => (joint (P q) (Y q) L d).mass z) s w :=
  (tilted_cont hd hp hy z.2 (Nat.le_of_lt_succ z.1.isLt)).div
    (normalizer_cont hd hp hy) (Z_pos _ _ _ _).ne'

end LinearCycles.Cuts
end
