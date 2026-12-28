module

public import LinearCycles.SlotEdges

/-! The actual raw slot coefficients, including both directions.
The extra exponential factor in the budget is used for locality. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Geometry
open DirectedCycles Finset Real
open scoped Classical

variable {V : Type} {X : Digraph V} {K L : Kernel V} {x y z : V} {p q : ℝ}

open Kernel
variable [Fintype V] {M N : ℕ}

abbrev Slots (N M : ℕ) := Fin N × Fin M × Fin M

def gap (a : Slots N M) : ℕ := a.1.val + 1
def price (a : Slots N M) := exp (-3*(gap a : ℝ)) / (4*(M:ℝ)^2)

theorem exp_series (n : ℕ) :
    ∑ k ∈ range n, exp (-2*((k:ℝ)+1)) ≤ 1 - exp (-2*(n:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,mul_add,mul_one,exp_add]
    have hs : exp (-2) ≤ 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])
    nlinarith [exp_pos (-2*n)]

theorem price_cheap (N M : ℕ) (hm : 1 ≤ M) :
    Cheap (price (N := N) (M := M)) gap := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  refine ⟨fun a => by unfold price; positivity,?_⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin N, exp (-2*((i.val:ℝ)+1))/2 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [price,gap,Nat.cast_add,Nat.cast_one,sum_const,card_univ,
        Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      rw [show -2*((i.val:ℝ)+1) = -3*((i.val:ℝ)+1) + ((i.val:ℝ)+1) by ring,
        exp_add (-3*((i.val:ℝ)+1)) ((i.val:ℝ)+1)]
      field_simp
      norm_num
    _ ≤ _ := by
      rw [← sum_div,Fin.sum_univ_eq_sum_range (fun k => exp (-2*((k:ℝ)+1)))]
      linarith [exp_series N,exp_pos (-2*N)]

variable {U : Slots N M → Kernel V}

theorem raw_pair (hu : ∀ i, Stochastic X (U i)) (i : Slots N M) (x y : V) :
    U i x y ≤ 4*(M:ℝ)^2 * exp (3*(gap i : ℝ)) * best (edge price U) x y := by
  have hm : 1 ≤ M := by have := i.2.1.isLt; omega
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have hb := slot_bound (price_cheap N M hm) hu i x y
  change exp (-3*(gap i : ℝ)) / (4*(M:ℝ)^2) * U i x y ≤ best (edge price U) x y at hb
  rw [neg_mul,exp_neg] at hb
  field_simp at hb
  linarith

end LinearCycles.Geometry
end
