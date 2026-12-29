module

public import LinearCycles.LogScore

/-! Bounds for the original weight and for the comparison weight of another test with the same root. All sums run over the actual list identities. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}

omit [DecidableEq I] in
theorem mass_bound (hc : S.Affordable D B W N) (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    (a : V × V) : S.mass D a W ≤ S.ceiling B a := by
  refine le_trans ?_ (compare_sum hc hB hW a)
  rw [mass,mass,Finset.sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [compare,factor,logFactor,mul_assoc,← exp_add]
  refine le_mul_of_one_le_right (hW q) (one_le_exp_iff.mpr ?_)
  linarith only [own B.signal (mem_rows.mp hq),
    mul_le_mul_of_nonneg_right hB.2.2 (Nat.cast_nonneg (α := ℝ) (S.radius a))]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem shared_point (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    (hb : S.member D b q) (he : a.1 = b.1) (hg : (S.radius a:ℝ) < S.gap b) :
    S.compare D B W a q ≤
      S.compare D B W b q * exp ((S.radius b:ℝ)/32 - S.energy B.signal b) := by
  rw [compare,compare,factor,factor,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hW q)
  unfold logFactor
  linarith only [gain B.signal hb he hg,
    mul_nonneg hB.2.1 (Nat.cast_nonneg (α := ℝ) (S.radius a)),
    mul_le_mul_of_nonneg_right hB.2.2 (Nat.cast_nonneg (α := ℝ) (S.radius b))]

omit [DecidableEq I] in
theorem shared_bound (hc : S.Affordable D B W N) (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    (he : a.1 = b.1) (hg : (S.radius a:ℝ) < S.gap b) :
    S.mass D b (S.compare D B W a) ≤ S.ceiling B b := by
  refine le_trans ?_ (compare_sum hc hB hW b)
  rw [mass,mass,Finset.sum_mul]
  exact sum_le_sum fun q hq => shared_point hB hW (mem_rows.mp hq) he hg

def visiting (S : Scheme V) (D : Lists I V Ω) (a : V × V) (v : V) :=
  (S.rows D a).filter fun q => v ∈ D.foot q

omit [DecidableEq I] in
theorem cross_rows (hb : S.valid (a.1,z)) :
    S.visiting D a z ⊆ S.rows D (a.1,z) := by
  intro q hq
  obtain ⟨hr,hz⟩ := mem_filter.mp hq
  obtain ⟨_,hs,hv,_⟩ := mem_rows.mp hr
  exact mem_rows.mpr ⟨hb,hs,hv,hz⟩

omit [DecidableEq I] in
theorem cross_bound (hc : S.Affordable D B W N) (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    (hb : S.valid (a.1,z)) (hg : (S.radius a:ℝ) < S.gap (a.1,z)) :
    ∑ q ∈ S.visiting D a z, S.compare D B W a q ≤ S.ceiling B (a.1,z) :=
  (sum_le_sum_of_subset_of_nonneg (cross_rows hb) (fun _ _ _ =>
    compare_nn hW S D B a _)).trans (shared_bound hc hB hW rfl hg)

end Scheme

end LinearCycles.ListChoice
end
