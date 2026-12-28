module

public import LinearCycles.SymmetricRoute

/-! An independent variable on each arc. The nonempty values
specify a color, an outside endpoint and a uniform translating automorphism. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {J : Arc V → V → ℝ} {p : ℝ}
  {e f : Arc V}

abbrev Choice (X : Digraph V) := Option (Bool × V × GroupOf X)

def color (X : Digraph V) (d : Bool) (_ : Arc V) (x : Choice X) : Prop :=
  ∃ u g, x = some (d,u,g)

def endpoint (e : Arc V) (x : Choice X) : V :=
  match x with
  | none => e.1
  | some (_,u,_) => u

def seed (x : Choice X) : GroupOf X :=
  match x with
  | none => 1
  | some (_,_,g) => g

structure Rates (p : ℝ) (J : Arc V → V → ℝ) : Prop where
  rate : 0 < p
  nn : ∀ e u, 0 ≤ J e u
  cap : ∀ e, 2*p*(∑ u, J e u) ≤ 1

variable (b : Rates p J)

def arcLaw (X : Digraph V) (b : Rates p J) (e : Arc V) : Law (Choice X) where
  mass
    | none => 1 - 2*p*∑ u, J e u
    | some (_,u,g) => p * J e u * (flat (GroupOf X)).mass g
  nonneg
    | none => sub_nonneg.mpr (b.cap e)
    | some (_,u,g) => mul_nonneg (mul_nonneg b.rate.le (b.nn _ _)) ((flat _).nonneg _)
  norm := by
    rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,Law.norm,mul_one]
    ring

omit [Fintype V] in
theorem separate_colors (e : Arc V) (x : Choice X) : color X false e x → ¬color X true e x := by
  rintro ⟨_,_,rfl⟩ ⟨_,_,h⟩
  cases h

theorem arcLaw_color (X : Digraph V) (b : Rates p J) (e : Arc V) (d : Bool) :
    (arcLaw X b e).prob (color X d e) = p * ∑ u, J e u := by
  rw [prob_sum,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  cases d <;> simp [color,Fintype.sum_prod_type,arcLaw,← Finset.mul_sum,Law.norm]

theorem active_mean (X : Digraph V) (b : Rates p J) (e : Arc V) (F : V → GroupOf X → ℝ) :
    (arcLaw X b e).mean (fun t =>
      if ∃ d, color X d e t then F (endpoint e t) (seed t) else 0) =
    2*p * ∑ u, J e u * (flat (GroupOf X)).mean (F u) := by
  rw [mean,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Fintype.sum_prod_type,color,arcLaw,endpoint,seed]
  simp only [Law.mean,mul_assoc,← Finset.mul_sum]
  ring

end LinearCycles.Tests
end
