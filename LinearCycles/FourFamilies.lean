module

public import LinearCycles.StretchFamily

/-! Simultaneous avoidance in four families with one common probability scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}

theorem choose_four (A B C D : Family V Ω)
    (ha : A.Bounds P X r o L H) (hb : B.Bounds P X r o L H)
    (hc : C.Bounds P X r o L H) (hd : D.Bounds P X r o L H)
    (hl : 0 ≤ L) (hh : L+7 ≤ H) :
    ∃ z, (independent P).mass z ≠ 0 ∧ A.pass z ∧ B.pass z ∧ C.pass z ∧ D.pass z := by
  have he := Family.join_bounds P _ _ (Family.join_bounds P _ _ ha hb)
    (Family.join_bounds P _ _ hc hd)
  obtain ⟨z,hz,h⟩ := Family.choose P _ he (by linarith) (by linarith)
  obtain ⟨hu,hv⟩ := (Family.pass_join _ _ z).mp h
  obtain ⟨ha,hb⟩ := (A.pass_join B z).mp hu
  exact ⟨z,hz,ha,hb,(C.pass_join D z).mp hv⟩

end LinearCycles.Law
end
