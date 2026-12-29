module

public import LinearCycles.ResidualLoad
public import LinearCycles.TupleMean

/-! Sum the ordered products over all sites. The expected incidence at a source uses its total expected load, multiplied by the number of positions and the small site moment. -/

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

def productTest (n : ℕ) (a r : ℝ) (t : Fin (n+1) → I) (x : ∀ i, Ω i) :=
  productWeight U n a r (fun i v => Y i v x) t

include hd
omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem product_dep (a r : ℝ) (t : Fin (n+1) → I) :
    Depends (footprint S t) (productTest U Y n a r t) := by
  intro x y he
  exact congrArg (2/(a*(r/2)^n) * ·) (sum_congr rfl fun v _ =>
    ticket_dep U S (fun i => Y i v) (fun i => hd i v) t univ x y he)

include hi
theorem product_mean (a r : ℝ) (t : Fin (n+1) → I) :
    (independent P).mean (productTest U Y n a r t) =
      productWeight U n a r (fun i v => (independent P).mean (Y i v)) t := by
  unfold productTest productWeight
  rw [Law.scale,Law.sum]
  exact congrArg (2/(a*(r/2)^n) * ·) (sum_congr rfl fun v _ =>
    ticket_mean U P S (fun i => Y i v) (fun i => hd i v) hi t univ)

omit hd hi in
theorem product_incidence (ha : 0 < a) (hr : 0 < r) (hμ : 0 ≤ μ)
    (hy : ∀ i v, 0 ≤ y i v) (hs : ∀ v, ∑ i, y i v ≤ μ)
    (hj : ∑ v, through U (fun i => y i v) j ≤ M) (n : ℕ) :
    through (footprint U) (productWeight U n a r y) j ≤
      2/(a*(r/2)^n) * ((n+1:ℝ)*(M * μ^n)) := by
  rw [product_through]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (sum_le_sum fun v _ => (through_upper U (fun i => hy i v) j n).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun i _ => hy i v) (hs v) n)
        (sum_nonneg fun i _ => hy i v)) (by positivity))) ?_
  rw [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity)

theorem product_risk (ha : 0 < a) (hr : 0 < r) (hμ : 0 ≤ μ)
    (hy : ∀ i v x, 0 ≤ Y i v x) (hs : ∀ v, ∑ i, (independent P).mean (Y i v) ≤ μ)
    (hj : ∑ v, through U (fun i => (independent P).mean (Y i v)) j ≤ M) (n : ℕ) :
    through (footprint U) (fun t => (independent P).mean (productTest U Y n a r t)) j ≤
      2/(a*(r/2)^n) * ((n+1:ℝ)*(M * μ^n)) := by
  simp_rw [product_mean U P S Y hd hi]
  exact product_incidence U ha hr hμ (fun i v => Law.ge_zero _ (hy i v)) hs hj n

end LinearCycles.Allocation
end
