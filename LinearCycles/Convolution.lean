module

public import LinearCycles.Kernels

/-! Composition of invariant transition kernels, with a mixture of one and
three steps expressed as either a right or a left extension. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L R : Kernel V}

def conv (A B : Kernel V) : Kernel V := fun x y => ∑ v, A x v * B v y
def mix (A B : Kernel V) : Kernel V := fun x y => (A x y + B x y) / 2
def stay : Kernel V := fun x y => if x = y then 1 else 0
def pad (A : Kernel V) := mix stay (two A)
def Q (A : Kernel V) := mix A (conv A (two A))

theorem conv_assoc (A B C : Kernel V) : conv (conv A B) C = conv A (conv B C) := by
  funext x y
  simp only [conv,sum_mul,Finset.mul_sum,mul_assoc]
  exact sum_comm

theorem conv_stochastic (h : Stochastic X K) (g : Stochastic X L) : Stochastic X (conv K L) := by
  constructor
  · exact fun a b => sum_nonneg fun v _ => mul_nonneg (h.nonneg _ _) (g.nonneg _ _)
  · intro a
    unfold conv
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,g.row,mul_one]
    exact h.row a
  · intro b
    unfold conv
    rw [sum_comm]
    simp_rw [← sum_mul,h.col,one_mul]
    exact g.col b
  intro e a b
  symm
  unfold conv
  exact Fintype.sum_equiv e.toEquiv _ _ fun v => by simp [h.inv e,g.inv e]

theorem mix_stochastic (h : Stochastic X K) (g : Stochastic X L) : Stochastic X (mix K L) := by
  constructor
  · exact fun a b => div_nonneg (add_nonneg (h.nonneg _ _) (g.nonneg _ _)) (by norm_num)
  · intro a; simp only [mix,← sum_div,sum_add_distrib,h.row,g.row]; norm_num
  · intro b; simp only [mix,← sum_div,sum_add_distrib,h.col,g.col]; norm_num
  exact fun e a b => by rw [mix,mix,h.inv,g.inv]

theorem stay_stochastic : Stochastic X stay := by
  constructor
  · intro a b; unfold stay; split <;> norm_num
  · intro a; simp [stay]
  · intro b; simp [stay]
  intro g a b; simp [stay]

theorem pad_stochastic (h : Stochastic X K) : Stochastic X (pad K) :=
  mix_stochastic stay_stochastic (conv_stochastic h h)

theorem Q_stochastic (h : Stochastic X K) : Stochastic X (Q K) :=
  mix_stochastic h (conv_stochastic h (conv_stochastic h h))

theorem Q_right (K : Kernel V) : conv K (pad K) = Q K := by
  funext x y
  simp [conv,pad,mix,stay,Q,mul_div_assoc',mul_add,mul_ite,
    ← sum_div,sum_add_distrib]

theorem Q_left (K : Kernel V) : conv (pad K) K = Q K := by
  have h : conv (two K) K = conv K (two K) := conv_assoc K K K
  funext x y
  rw [Q,mix,← h]
  simp [conv,pad,mix,stay,div_mul_eq_mul_div,add_mul,ite_mul,← sum_div,sum_add_distrib]

theorem K_le_Q (h : Stochastic X K) (x y : V) : K x y ≤ 2 * Q K x y := by
  have h₁ : 0 ≤ conv K (two K) x y := (conv_stochastic h (conv_stochastic h h)).nonneg x y
  rw [Q,mix]; linarith

theorem cube_le_Q (h : Stochastic X K) (x y : V) :
    conv K (two K) x y ≤ 2 * Q K x y := by
  rw [Q,mix]; linarith [h.nonneg x y]

theorem square_le_Q (h : Stochastic X K) (x y : V) :
    two K x y ≤ 4 * two (Q K) x y := by
  unfold two
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro v _
  exact (mul_le_mul (K_le_Q h x v) (K_le_Q h v y) (h.nonneg _ _)
    ((h.nonneg _ _).trans (K_le_Q h _ _))).trans_eq (by ring)

theorem Q_max (h : Stochastic X K) {p : ℝ} (hm : ∀ a b, K a b ≤ p)
    (x y : V) : Q K x y ≤ p := by
  rw [← Q_left]
  have g := pad_stochastic h
  calc
    _ ≤ ∑ v, pad K x v * p := sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hm v y) (g.nonneg x v)
    _ = p := by rw [← sum_mul,g.row,one_mul]

end LinearCycles.Kernel
end
