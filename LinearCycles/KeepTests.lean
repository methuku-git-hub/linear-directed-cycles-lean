module

public import LinearCycles.ChargeSupport

/-! The surviving variables include every variable in a test
formed from the final sample. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

def zone {J I : Type} [Fintype I] (U : I → Finset J) (a : I → ℝ) (e : J) :=
  univ.filter fun i => e ∈ U i ∧ ∀ k ∈ U i, through U a k < 1

theorem in_zone {J I : Type} [Fintype I] {U : I → Finset J} {a : I → ℝ} {e : J} {i : I}
    (he : e ∈ U i) (h : ∀ k ∈ U i, through U a k < 1) : i ∈ zone U a e :=
  mem_filter.mpr ⟨mem_univ _,he,h⟩

structure Kept (R : Bool → Finset (Arc V)) (C : Bool → ∀ e, Ω e → Prop)
    (U : TestId V → Finset (Arc V)) (Z : Finset V) (W : Kernel V)
    (x : ∀ e, Ω e) (a : TestId V → ℝ) : Prop where
  valid : ∀ e : Active R, e.val ∈ arcs Z W
  chosen : ∀ e : Active R, ∃ d, C d e.val (x e.val)
  load : ∀ e : Active R, through U a e.val < 1

variable {C : Bool → ∀ e, Ω e → Prop} {U : TestId V → Finset (Arc V)}
  {x : ∀ e, Ω e} {a : TestId V → ℝ}

theorem kept_actual :
    Kept (surviving C U Z W x a) C U Z W x a := by
  have h (e : Active (surviving C U Z W x a)) :
      ∃ d, (e.val ∈ arcs Z W ∧ C d e.val (x e.val)) ∧ through U a e.val < 1 := by
    rcases mem_union.mp e.property with h|h
    · exact ⟨false,(survives U C).mp h⟩
    exact ⟨true,(survives U C).mp h⟩
  refine ⟨fun e => (h e).choose_spec.1.1,fun e => ⟨_,(h e).choose_spec.1.2⟩,
    fun e => (h e).choose_spec.2⟩

theorem Kept.turn (hk : Kept R C U Z W x a) (q : Cell (Active R))
    (hq : q ∈ cells start finish) (hd : q.1 ≠ q.2) :
    live C Z W x (pair q) :=
  ⟨⟨hk.valid _,hk.valid _,(mem_filter.mp hq).2,fun h => hd (Subtype.ext h)⟩,
    hk.chosen _,hk.chosen _⟩

theorem Kept.low (hk : Kept R C U Z W x a) (q : Cell (Active R))
    (k : Arc V) (he : k ∈ ends (pair q)) : through U a k < 1 := by
  rcases (ends_pair _ _).mp he with rfl|rfl
  · exact hk.load q.1
  exact hk.load q.2

omit [Fintype V] in
theorem pivot {e : Active R} {q : Cell (Active R)} (he : Occupies q e) :
    e.val ∈ ends (pair q) :=
  (ends_pair _ _).mpr (he.imp (congrArg Subtype.val) (congrArg Subtype.val))

end LinearCycles.Tests
end
