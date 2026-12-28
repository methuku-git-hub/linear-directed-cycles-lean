module

public import LinearCycles.ObservedInfo
public import LinearCycles.CommonRows

/-! The two reference laws at an observed lazy step. Their distance
controls the orbit-weighted variation of the initial endpoint kernel. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}
open Kernel Subdivision
variable {V : Type} [Fintype V] [Nonempty V] {X : Digraph V}
  {J K L : Kernel V} {w : Edge X → ℝ}

abbrev Observation (V : Type) := V × V × V

def refLaw (h : Stochastic X J) (k : Stochastic X K)
    (atStep : V → V → V) : Law (Observation V) where
  mass t := J t.1 t.2.1 * K (atStep t.1 t.2.1) t.2.2 / Fintype.card V
  nonneg t := div_nonneg (mul_nonneg (h.nonneg _ _) (k.nonneg _ _)) (by positivity)
  norm := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,← sum_div,← Finset.mul_sum,k.row,mul_one,h.row,
      sum_const,card_univ,nsmul_eq_mul]
    exact div_self (by positivity)

def first (h : Stochastic X J) (k : Stochastic X K) := refLaw h k (fun x _ => x)
def second (h : Stochastic X J) (k : Stochastic X K) := refLaw h k (fun _ y => y)

def gap (P Q : Law A) := ∑ t, |P.mass t - Q.mass t|

theorem gap_triangle (P Q R : Law A) : gap P R ≤ gap Q P + gap Q R := by
  rw [gap,gap,gap,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [abs_sub_comm (Q.mass t) (P.mass t)]
  exact abs_sub_le _ _ _

theorem gap_reference (h : Stochastic X J) (k : Stochastic X K) (l : Stochastic X L) :
    gap (first h k) (second h l) = (∑ x, ∑ y, J x y * rowCost K L x y) / Fintype.card V := by
  rw [gap,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,first,second,refLaw,← sub_div,← mul_sub,
    abs_div,abs_mul,abs_of_nonneg (h.nonneg _ _),abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _),
    ← sum_div,← Finset.mul_sum,rowCost]

theorem ref_smooth (ht : VertexTransitive X) (hw : w ∈ domain (Edge X))
    (k : Stochastic X K) (l : Stochastic X L) :
    average X w K ≤ 2 * gap (first (lazy_stochastic ht hw) k) (second (lazy_stochastic ht hw) l) := by
  rw [gap_reference,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := sum_le_sum (s := univ) fun x _ => avg_smooth ht k l hw x
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,← Finset.mul_sum] at he
  exact he

theorem smooth_divergence (ht : VertexTransitive X) (hw : w ∈ domain (Edge X))
    (k : Stochastic X K) (l : Stochastic X L) (P : Law (Observation V))
    (h₁ : AC P.mass (first (lazy_stochastic ht hw) k).mass)
    (h₂ : AC P.mass (second (lazy_stochastic ht hw) l).mass)
    {η : ℝ} (hp : 0 ≤ η) :
    η * average X w K ≤ 2 * (cost P.mass (first (lazy_stochastic ht hw) k).mass +
      cost P.mass (second (lazy_stochastic ht hw) l).mass + 2*η^2) := by
  let U := first (lazy_stochastic ht hw) k
  let W := second (lazy_stochastic ht hw) l
  have hu : η * gap P U ≤ cost P.mass U.mass + η^2 :=
    variation_bound P.nonneg U.nonneg P.norm U.norm h₁ η
  have hv : η * gap P W ≤ cost P.mass W.mass + η^2 :=
    variation_bound P.nonneg W.nonneg P.norm W.norm h₂ η
  have hh : average X w K ≤ 2 * (gap P U + gap P W) := (ref_smooth ht hw k l).trans
    (mul_le_mul_of_nonneg_left (gap_triangle U P W) (by norm_num))
  change _ ≤ 2 * (cost P.mass U.mass + cost P.mass W.mass + 2*η^2)
  linarith [mul_le_mul_of_nonneg_left hh hp]

end LinearCycles.Info
end
