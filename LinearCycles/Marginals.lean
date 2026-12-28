module

public import LinearCycles.Middle

/-! Invariant triples, their three two-point marginals and mass transport. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles
open scoped Classical

abbrev Triple (V : Type) := V → V → V → ℝ
abbrev Mask (V : Type) := V → V → V → Prop

variable {V : Type} [Fintype V] {X : Digraph V} {K : Kernel V}

def Sym (X : Digraph V) (A : Kernel V) : Prop :=
  ∀ g : Automorphism X, ∀ a b, A (g.toEquiv a) (g.toEquiv b) = A a b
def Sym3 (X : Digraph V) (U : Triple V) : Prop :=
  ∀ g : Automorphism X, ∀ a v b, U (g.toEquiv a) (g.toEquiv v) (g.toEquiv b) = U a v b

def row (A : Kernel V) (a : V) := ∑ b, A a b
def col (A : Kernel V) (b : V) := ∑ a, A a b
def left (U : Triple V) (a v : V) := ∑ b, U a v b
def right (U : Triple V) (v b : V) := ∑ a, U a v b
def outer (U : Triple V) (a b : V) := ∑ v, U a v b
def full (K : Kernel V) (a v b : V) := K a v * K v b

theorem Sym.rows (h : Sym X K) (ht : VertexTransitive X) (a b : V) :
    row K a = row K b := by
  obtain ⟨g,rfl⟩ := ht a b
  exact Fintype.sum_equiv g.toEquiv _ _ fun x => (h g a x).symm

theorem Sym.cols (h : Sym X K) (ht : VertexTransitive X) (a b : V) :
    col K a = col K b := by
  obtain ⟨g,rfl⟩ := ht a b
  exact Fintype.sum_equiv g.toEquiv _ _ fun x => (h g x a).symm

theorem Sym.balance (h : Sym X K) (ht : VertexTransitive X) (a b : V) :
    row K a = col K b := by
  have hc : (Fintype.card V : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)).ne'
  apply mul_left_cancel₀ hc
  have he : ∑ x, row K x = ∑ x, col K x := sum_comm
  rw [sum_congr rfl (fun x _ => h.rows ht x a),
      sum_congr rfl (fun x _ => h.cols ht x b)] at he
  simpa using he

variable {U : Triple V}

theorem full_sym (h : Stochastic X K) : Sym3 X (full K) := by
  intro g a v b
  simp only [full,h.inv]

theorem Sym3.left (h : Sym3 X U) : Sym X (left U) := by
  intro g a v; symm
  exact Fintype.sum_equiv g.toEquiv _ _ fun b => (h g a v b).symm

theorem Sym3.right (h : Sym3 X U) : Sym X (right U) := by
  intro g v b; symm
  exact Fintype.sum_equiv g.toEquiv _ _ fun a => (h g a v b).symm

theorem Sym3.outer (h : Sym3 X U) : Sym X (outer U) := by
  intro g a b; symm
  exact Fintype.sum_equiv g.toEquiv _ _ fun v => (h g a v b).symm

theorem left_outer (U : Triple V) (a : V) : row (left U) a = row (outer U) a := sum_comm
theorem right_outer (U : Triple V) (b : V) : col (right U) b = col (outer U) b := sum_comm

theorem right_mass (h : Sym3 X U) (ht : VertexTransitive X) (a : V) :
    row (right U) a = row (outer U) a := by
  rw [h.right.balance ht a a,right_outer,← h.outer.balance ht a a]

theorem left_full (h : Stochastic X K) : left (full K) = K := by
  funext a v; simp only [left,full,← Finset.mul_sum,h.row,mul_one]

theorem right_full (h : Stochastic X K) : right (full K) = K := by
  funext v b; simp only [right,full,← sum_mul,h.col,one_mul]

theorem outer_full (K : Kernel V) : outer (full K) = two K := rfl

end LinearCycles.Kernel
end
