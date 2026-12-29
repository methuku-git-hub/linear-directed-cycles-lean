module

public import LinearCycles.GuardStage

/-! Use a bijective disclosure order for any nonempty finite family of independent coordinates. Keep the union of all its reservations. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces
variable {p : Plan} {F₀ D₂ : ℕ} (E : Experiment P V ρ δ N)

def Experiment.allSites (x : ∀ i, Ω i) := univ.biUnion fun i => E.reserve i (x i)

omit [DecidableEq ι] in
theorem Experiment.mem_all (x : ∀ i, Ω i) (v : V) :
    v ∈ E.allSites x ↔ ∃ i, v ∈ E.reserve i (x i) := by simp [Experiment.allSites]

theorem Experiment.stage [Nonempty ι] (hw : WindowScale p.radius N) (hr : ρ ≤ siteLimit N)
    (hf : 2*(3*D₂)+241 ≤ F₀) :
    ∃ J : ℕ → ι, Stage E p J (Fintype.card ι) F₀ D₂ := by
  let e := (Fintype.equivFin ι).symm
  let J := fun j : ℕ => if h : j < Fintype.card ι then e ⟨j,h⟩ else Classical.arbitrary ι
  refine ⟨J,?_,?_,hw,hr,hf⟩
  · refine eq_univ_of_forall fun i => ?_
    obtain ⟨j,rfl⟩ := e.surjective i
    exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,by simp [J,j.isLt]⟩
  intro i hi j hj h
  rw [show J i = e ⟨i,mem_range.mp hi⟩ from dite_eq_left _,show J j = e ⟨j,mem_range.mp hj⟩ from dite_eq_left _] at h
  exact congrArg Fin.val (e.injective h)

end LinearCycles.Guards
end
