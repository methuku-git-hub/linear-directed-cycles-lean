module

public import DirectedCycles.Basic
public import Mathlib.Data.ZMod.Basic

/-! Facets counted modulo two, allowing repeated vertices and keeping
the order of the remaining list. Taking the boundary twice cancels. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

abbrev Test (A : Type) := List A → ZMod 2

def prepend (a : A) (f : Test A) : Test A := fun l => f (a :: l)

def side : Test A → List A → ZMod 2
  | _, [] => 0
  | f, a :: l => f l + side (prepend a f) l

theorem cancel₂ (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

theorem side_add (f g : Test A) (l : List A) :
    side (f+g) l = side f l + side g l := by
  induction l generalizing f g with
  | nil => simp [side]
  | cons a l ih =>
    have he : prepend a (f+g) = prepend a f + prepend a g := rfl
    rw [side,he,ih,side,side,Pi.add_apply]
    abel

theorem side_zero (l : List A) : side 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [side,show prepend a (0 : Test A) = 0 from rfl,ih,Pi.zero_apply,add_zero]

theorem prepend_side (a : A) (f : Test A) : prepend a (side f) = f + side (prepend a f) := by
  funext l
  exact side.eq_2 _ _ _

theorem side_side (f : Test A) (l : List A) : side (side f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [side,prepend_side,side_add,ih,add_zero,cancel₂]

theorem side_congr {f g : Test A} {l : List A}
    (h : ∀ t : List A, t.Sublist l → t.length+1 = l.length → f t = g t) :
    side f l = side g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [side,side,h l (List.sublist_cons_self _ _) rfl]
    exact congrArg (_ + ·) (ih fun t ht he =>
      h (a::t) (ht.cons_cons _) (by simp [he]))

theorem side_witness {f : Test A} {l : List A} (h : side f l ≠ 0) :
    ∃ t : List A, t.Sublist l ∧ t.length+1 = l.length ∧ f t ≠ 0 := by
  by_contra! hn
  exact h ((side_congr (g := 0) hn).trans (side_zero _))

end LinearCycles.Subdivision
end
