module

public import LinearCycles.LocalFamily

/-! The empty family permits unconditional specialization of a simultaneous sampling result. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}

abbrev noTests (V : Type) (Ω : ι → Type) : Family V Ω where
  Id := Empty
  size := Empty.elim
  centers := Empty.elim
  bad := Empty.elim

theorem noTests_bounds :
    (noTests V Ω).Bounds P X r o L H := by
  refine ⟨fun i => Empty.elim i,fun i => Empty.elim i,fun i => Empty.elim i,?_,
    fun i => Empty.elim i⟩
  intro v n
  refine (Nat.cast_le.mpr (card_le_univ _)).trans ?_
  change (Fintype.card Empty:ℝ) ≤ _
  simp [(exp_pos _).le]

end LinearCycles.Law
end
