module

public import LinearCycles.CutRegularity

/-! Record the intermediate lazy vertex at any boundary. Both observations
of a step transform under translation by the frame of an earlier prefix. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable {i j : ℕ} {ht : VertexTransitive X} {P : Law T}
variable {x y : List (Letter X T)} {a : Letter X T}

def middle (e : V) : List (Letter X T) → V
  | [] => e
  | a::_ => a.1.1.1

def mid (ht : VertexTransitive X) (e : V) (i : ℕ) (x : List (Letter X T)) :=
  frame ht e (x.take i) • middle e (x.drop i)

section
omit [Fintype V] [Fintype T]
variable (ht : VertexTransitive X) (e : V)

theorem position_zero (x : List (Letter X T)) : position ht e 0 x = e := by
  simp [position,endpoint,frame]

theorem position_prefix (x y : List (Letter X T)) (i : ℕ) :
    position ht e (x.length+i) (x++y) = frame ht e x • position ht e i y := by
  simp [position,List.take_append,List.take_of_length_le (Nat.le_add_right x.length i),endpoint_append]

theorem mid_prefix (x y : List (Letter X T)) (i : ℕ) :
    mid ht e (x.length+i) (x++y) = frame ht e x • mid ht e i y := by
  simp [mid,List.take_append,List.take_of_length_le (Nat.le_add_right x.length i),← List.drop_drop,frame_append,mul_smul]

theorem position_pre (y : List (Letter X T)) (hi : i ≤ x.length) :
    position ht e i (x++y) = position ht e i x := by
  rw [position,position,List.take_append_of_le_length hi]

theorem mid_pre (y : List (Letter X T)) (hi : i < x.length) :
    mid ht e i (x++y) = mid ht e i x := by
  have he : x.drop i ≠ [] := by
    intro hz
    have hu := List.length_drop (l := x) (i := i)
    rw [hz,List.length_nil] at hu
    omega
  rw [mid,mid,List.take_append_of_le_length hi.le,List.drop_append_of_le_length hi.le]
  cases hx : x.drop i with
  | nil => exact False.elim (he hx)
  | cons => rfl

theorem position_succ (a : Letter X T) (x : List (Letter X T)) (i : ℕ) :
    position ht e (i+1) (a::x) = step ht e a • position ht e i x := by
  rw [position,List.take_succ_cons,endpoint,frame_cons,mul_smul]
  rfl

theorem mid_succ (a : Letter X T) (x : List (Letter X T)) (i : ℕ) :
    mid ht e (i+1) (a::x) = step ht e a • mid ht e i x := by
  rw [mid,List.take_succ_cons,List.drop_succ_cons,frame_cons,mul_smul]
  rfl

theorem mid_cons (a : Letter X T) (x : List (Letter X T)) :
    mid ht e 0 (a::x) = a.1.1.1 := by simp [mid,middle,frame]

end

theorem lazy_supported (hq : q ∈ domain (Edge X)) (ha : (draw ht e r q P).mass a ≠ 0) :
    lazyStep X q e a.1.1.1 ≠ 0 := by
  have hu : (pairLaw ht e r q).mass a.1.1 ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  rw [← Prod.eta a.1.1,pair_mass ht hq] at hu
  exact left_ne_zero_of_mul hu

theorem mid_arc (hq : q ∈ domain (Edge X)) (hx : Supported ht e r P q x)
    (hi : i < x.length) (g : Aut X) :
    lazyStep X q (g • position ht e i x) (g • mid ht e i x) ≠ 0 := by
  induction x generalizing i g with
  | nil => simp at hi
  | cons a x ih =>
    cases i with
    | zero =>
      rw [position_zero,mid_cons]
      have he := (lazy_stochastic ht hq).inv (⟨g.val,g.property⟩ : Automorphism X) e a.1.1.1
      exact he.trans_ne (lazy_supported hq (support_head hx))
    | succ i =>
      rw [position_succ,mid_succ,← mul_smul,← mul_smul]
      exact ih (support_tail hx) (by simpa using hi) _

end LinearCycles.Pieces
end
