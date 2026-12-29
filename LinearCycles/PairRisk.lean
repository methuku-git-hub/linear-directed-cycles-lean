module

public import LinearCycles.PairSingle

/-! For pairs the expected incidence is at most twice the total at the specified source times the maximum aggregate load at a site, divided by capacity. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable [Fintype I] [Fintype V] {A : Finset J} {j : J} {y : I → V → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (S : I → Finset ι)
variable (Y : I → V → (∀ i, Ω i) → ℝ)
  (hd : ∀ i v, Depends (S i) (Y i v))
  (hi : ∀ i j, Disjoint (U i) (U j) → Disjoint (S i) (S j))

include hd hi
theorem pair_risk (hc : 0 < r) (hμ : 0 ≤ μ)
    (hy : ∀ i v x, 0 ≤ Y i v x) (hs : ∀ v, ∑ i, (independent P).mean (Y i v) ≤ μ)
    (hj : ∑ v, through U (fun i => (independent P).mean (Y i v)) j ≤ M) :
    through (footprint U) (fun t => (independent P).mean (productTest U Y 1 4 r t)) j ≤
      2*M*μ/r := by
  refine (product_risk U P S Y hd hi (by norm_num : (0:ℝ) < 4) hc hμ hy hs hj 1).trans_eq ?_
  push_cast
  field_simp
  ring

omit hd hi in
theorem point_through (f : I → ℝ) (i : I) : through (fun i => {i}) f i = f i := by
  simp [through,sum_filter]

end LinearCycles.Allocation
end
