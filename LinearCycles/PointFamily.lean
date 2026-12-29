module

public import LinearCycles.FamilyJoin

/-! A single local test at each vertex. The bound on the number of nearby tests follows from the volume of an underlying ball. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}

variable [Fintype V] (A : V → (∀ i, Ω i) → Prop)

abbrev atPoints : Family V Ω where
  Id := V
  size _ := 1
  centers v := {v}
  bad := A

theorem point_bounds (hl : 0 ≤ L)
    (hv : ∀ v, ((around X (100*r) v).card:ℝ) ≤ exp L)
    (hd : ∀ v, ReadsOn P (region X r o {v}) (A v))
    (hp : ∀ v, (independent P).prob (A v) ≤ exp (-H)) :
    (atPoints A).Bounds P X r o (6*L) H := by
  refine ⟨fun _ => Nat.one_pos,fun v => (card_singleton v).le,hd,?_,?_⟩
  · intro v n
    by_cases h : n = 1
    · subst n
      have hu : (atPoints A).close X r v ⊆ around X (100*r) v := by
        intro u hu
        obtain ⟨w,hw,h'⟩ := (mem_filter.mp hu).2
        have : w = u := mem_singleton.mp hw
        subst w
        exact mem_around.mpr (reverse_underlying h')
      refine (Nat.cast_le.mpr (le_trans (card_filter_le _ _) (card_le_card hu))).trans
        ((hv v).trans (exp_le_exp.mpr ?_))
      push_cast
      linarith
    have he := Ne.symm h
    simp only [atPoints,he,filter_false,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  intro i
  simpa only [atPoints,Nat.cast_one,mul_one] using hp i

end LinearCycles.Law
end
