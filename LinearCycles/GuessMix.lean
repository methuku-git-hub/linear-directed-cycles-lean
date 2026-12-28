module

public import LinearCycles.Guess
public import LinearCycles.CommonRows
public import LinearCycles.Span

/-! Convex mixtures retain list bounds. Further transitions contract
row distances and preserve bounds on the maximum atom. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {A B E : Kernel V} {D ξ : ℝ}
variable {I : Type} [Fintype I] {w : I → ℝ} {F : I → Kernel V}

theorem Guess.mix (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ i, Guess A (F i) D ξ) : Guess A (blend w F) D ξ := by
  intro a S hS
  have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i a S hS) (hw i)
  rw [← Finset.sum_mul,hs,one_mul] at he
  simp only [blend,Finset.mul_sum,mul_left_comm (A _ _) (w _)]
  conv_lhs =>
    arg 2; ext b; rw [sum_comm]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  exact he

theorem blend_comp (w : I → ℝ) (F : I → Kernel V) (A : Kernel V) :
    conv (blend w F) A = blend w (fun i => conv (F i) A) := by
  funext x y
  simp only [conv,blend,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

theorem variation_comp (he : Stochastic X E) (A : Kernel V) (x y : V) :
    variation (conv A E) x y ≤ variation A x y := by
  unfold variation conv
  calc
    _ ≤ ∑ b, ∑ a, |A x a - A y a| * E a b := by
      refine sum_le_sum fun b _ => ?_
      rw [← sum_sub_distrib]
      simpa only [← sub_mul,abs_mul,abs_of_nonneg (he.nonneg _ _)] using
        abs_sum_le_sum_abs (fun a => A x a * E a b - A y a * E a b) univ
    _ = _ := by
      rw [sum_comm]
      simp_rw [← Finset.mul_sum,he.row,mul_one]

theorem max_step (he : Stochastic X E) {ρ : ℝ} (hm : ∀ x y, A x y ≤ ρ) (x y : V) :
    conv A E x y ≤ ρ := by
  calc
    _ ≤ ∑ a, ρ * E a y := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (hm _ _) (he.nonneg _ _)
    _ = _ := by rw [← Finset.mul_sum,he.col,mul_one]

omit [Fintype V] in
theorem blend_span {r : ℕ} (w : I → ℝ) (h : ∀ i, Span X r (F i)) :
    Span X r (blend w F) := by
  intro x y he
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero he
  exact h i _ _ (right_ne_zero_of_mul hi)

def terminal (w : I → ℝ) (F : I → Kernel V) (A E : Kernel V) :=
  conv (conv (blend w F) A) E

theorem terminal_guess (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, Stochastic X (F i)) (ha : Stochastic X A) (he : Stochastic X E)
    (hg : ∀ i, Guess E (conv (F i) A) D ξ) :
    Guess (terminal w F A E) (terminal w F A E) D ξ := by
  have hb := blend_stochastic hw hs hf
  have hu := Guess.mix hw hs hg
  rw [← blend_comp] at hu
  exact (hu.append he).prepend (conv_stochastic hb ha)

end LinearCycles.Kernel
end
