module

public import LinearCycles.EnergySums

/-! Comparison weights, normalized mass, tangent weights and row prices. The two scalar parameters represent the current density and the accumulated normalization allowance. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

structure Board (V : Type) where
  signal : V × V → ℕ → ℝ
  unit : ℝ
  spent : ℝ

def Board.Admissible {V : Type} (B : Board V) := 0 < B.unit ∧ 0 ≤ B.spent ∧ B.spent ≤ 1/32

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}

def logFactor (S : Scheme V) (D : Lists I V Ω) (B : Board V) (a : V × V) (q : Item Ω) :=
  S.omitted D B.signal a q - B.spent * S.radius a

def factor (S : Scheme V) (D : Lists I V Ω) (B : Board V) (a : V × V) (q : Item Ω) :=
  exp (S.logFactor D B a q)

def compare (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (a : V × V) (q : Item Ω) := W q * S.factor D B a q

def mass (S : Scheme V) (D : Lists I V Ω) (a : V × V) (W : Item Ω → ℝ) :=
  ∑ q ∈ S.rows D a, W q

def normal (S : Scheme V) (B : Board V) (a : V × V) := B.unit * S.scale a

def load (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (a : V × V) :=
  S.mass D a (S.compare D B W a) / S.normal B a

def score (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (a : V × V) :=
  log (1+S.load D B W a) - log 3 - ∑ h ∈ S.steps a, B.signal a h

def tangent (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (a : V × V) (q : Item Ω) :=
  S.compare D B W a q / (S.normal B a * (1+S.load D B W a))

def share (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (a : V × V) :=
  S.load D B W a / (1+S.load D B W a)

def excess (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (q : Item Ω) :=
  ∑ a ∈ S.tests D q, (max (S.score D B W a) 0)^2

def price (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (N : ℕ) (q : Item Ω) :=
  (∑ a ∈ S.tests D q, S.factor D B a q) / (N:ℝ)^30 + min 1 (S.excess D B W q)

def Affordable (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (N : ℕ) :=
  ∀ q, 0 < W q → S.price D B W N q < 1

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem factor_pos (S : Scheme V) (D : Lists I V Ω) (B : Board V) (a : V × V) (q : Item Ω) :
    0 < S.factor D B a q := exp_pos _

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem compare_nn (hW : ∀ q, 0 ≤ W q) (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (a : V × V) (q : Item Ω) : 0 ≤ S.compare D B W a q :=
  mul_nonneg (hW q) (S.factor_pos D B a q).le

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem normal_pos (hB : B.Admissible) (S : Scheme V) (a : V × V) : 0 < S.normal B a :=
  mul_pos hB.1 (exp_pos _)

omit [DecidableEq I] in
theorem load_nn (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q) (S : Scheme V) (D : Lists I V Ω)
    (a : V × V) : 0 ≤ S.load D B W a :=
  div_nonneg (sum_nonneg fun q _ => compare_nn hW S D B a q) (normal_pos hB S a).le

omit [DecidableEq I] in
theorem tangent_total (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (a : V × V) :
    S.mass D a (S.tangent D B W a) = S.share D B W a := by
  unfold mass tangent
  rw [← Finset.sum_div,div_mul_eq_div_div]
  rfl

end Scheme

end LinearCycles.ListChoice
end
