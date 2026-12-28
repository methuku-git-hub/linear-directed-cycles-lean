module

public import LinearCycles.BoundaryParity

/-! A subdivision cones the subdivisions of all facets to the
centroid. Internal faces cancel even with multiplicities. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

variable (z : List A → A)

def fill : ℕ → Test A → Test A
  | 0,f => f
  | n+1,f => fun l => side (fill n (prepend (z l) f)) l

theorem fill_add (n : ℕ) (f g : Test A) :
    fill z n (f+g) = fill z n f + fill z n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    funext l
    simp only [fill,Pi.add_apply]
    rw [show prepend (z l) (f+g) = prepend (z l) f + prepend (z l) g from rfl,
      ih,side_add]

theorem fill_side (n : ℕ) (f : Test A) : fill z n (side f) = side (fill z (n-1) f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    funext l
    simp only [fill,Nat.add_sub_cancel]
    rw [prepend_side,fill_add,side_add,ih,side_side,add_zero]

def divide (f : Test A) (l : List A) := fill z l.length f l

theorem divide_side (f : Test A) : divide z (side f) = side (divide z f) := by
  funext l
  rw [divide,fill_side]
  apply side_congr
  intro t _ he
  rw [he.symm,Nat.add_sub_cancel]; rfl

theorem rounds_side (n : ℕ) (f : Test A) :
    (divide z)^[n] (side f) = side ((divide z)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,divide_side]

inductive Flag : List A → List A → Prop where
  | nil : Flag [] []
  | step {l s t : List A} (sub : s.Sublist l) (len : s.length+1 = l.length) (h : Flag s t) :
      Flag l (z l :: t)

variable {z} {l t : List A}

theorem Flag.length (h : Flag z l t) : t.length = l.length := by
  induction h with
  | nil => rfl
  | step _ hl _ ih => rw [List.length_cons,ih,hl]

theorem Flag.member (h : Flag z l t) {a : A} (ha : a ∈ t) :
    ∃ s : List A, s.Sublist l ∧ s ≠ [] ∧ a = z s := by
  induction h with
  | nil => simp at ha
  | @step l s t hs hl _ ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨l,.refl _,fun h => by simp [h] at hl,rfl⟩
    obtain ⟨s',hs',hn,he⟩ := ih ha
    exact ⟨s',hs'.trans hs,hn,he⟩

theorem fill_witness {f : Test A} {n : ℕ} (h : fill z n f l ≠ 0) (hl : n = l.length) :
    ∃ t, Flag z l t ∧ f t ≠ 0 := by
  induction n generalizing l f with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp hl.symm
    subst l
    exact ⟨[],.nil,h⟩
  | succ n ih =>
    rw [fill] at h
    obtain ⟨s,hs,he,hf⟩ := side_witness h
    obtain ⟨t,ht,hh⟩ := ih hf (by omega)
    exact ⟨z l::t,.step hs he ht,hh⟩

end LinearCycles.Subdivision
end
