module

public import LinearCycles.CommonRows
public import LinearCycles.WeightedCut

/-! Tests against bounded functions of two endpoints control each
row of an invariant kernel, even when some stopping mass is omitted. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Kernel Subdivision DirectedCycles
variable {V : Type} [Fintype V] {X : Digraph V} {K H : Kernel V} {q : Edge X → ℝ}

def probe (K f : Kernel V) :=
  (∑ x, ∑ y, K x y * f x y) / Fintype.card V

def witness (K H : Kernel V) (x y : V) : ℝ := if K x y < H x y then -1 else 1

omit [Fintype V] in
theorem witness_bound (K H : Kernel V) (x y : V) : |witness K H x y| ≤ 1 := by
  unfold witness; split <;> norm_num

theorem probe_eq (ht : VertexTransitive X) (hK : Sym X K) (hH : Sym X H) (a : V) :
    probe K (witness K H) - probe H (witness K H) = rowCost K H a a := by
  have he (x y : V) : K x y * witness K H x y - H x y * witness K H x y = |K x y-H x y| := by
    rw [← sub_mul,witness]
    split
    next h => rw [abs_of_neg (sub_neg.mpr h)]; ring
    next h => rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)),mul_one]
  have hcost (b : V) : rowCost K H b b = rowCost K H a a := by
    obtain ⟨g,rfl⟩ := ht a b
    symm
    exact Fintype.sum_equiv g.toEquiv _ _ (fun y => by rw [hK g,hH g])
  have hc : (Fintype.card V : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)).ne'
  simp only [probe,← sub_div,← sum_sub_distrib,he]
  change (∑ b, rowCost K H b b) / _ = _
  simp_rw [hcost]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hc]

theorem probe_cost (ht : VertexTransitive X) (hK : Sym X K) (hH : Sym X H)
    (hq : q ∈ domain (Edge X))
    (h : ∀ f : Kernel V, (∀ a b, |f a b| ≤ 1) → |probe K f - probe H f| ≤ R) :
    average X q K ≤ average X q H + 2 * R := by
  have he (a) : rowCost K H a a ≤ R := by
    rw [← probe_eq ht hK hH a]
    exact (abs_le.mp (h _ (witness_bound _ _))).2
  have hs (x y : V) : variation K x y ≤ variation H x y + 2*R := by
    have ht' : variation K x y ≤ variation H x y + rowCost K H x x + rowCost K H y y := by
      rw [variation,variation,rowCost,rowCost,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      linarith [abs_sub_le (K x z) (H x z) (K y z),
        abs_sub_le (H x z) (H y z) (K y z),abs_sub_comm (K y z) (H y z)]
    linarith [he x,he y]
  calc
    _ ≤ ∑ e, q e * (variation H e.val.1 e.val.2 + 2*R) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hs _ _) (hq.1 e)
    _ = _ := by simp only [average,mul_add,sum_add_distrib,← Finset.sum_mul,hq.2,one_mul]

end LinearCycles.Cuts
end
