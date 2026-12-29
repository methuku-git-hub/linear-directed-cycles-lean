module

public import LinearCycles.InsertionStage

/-! A rule at each key determined by lower ranks has a unique fixed point. Values may be whole functions of the independent proposals. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme

variable {E : Type} [Zero E] {S : Scheme V}
    {U : (Key V → E) → Key V → E} {X : Key V → E}

def Determined (S : Scheme V) (U : (Key V → E) → Key V → E) :=
  ∀ j f g, (∀ i, S.rank i < S.rank j → f i = g i) → U f j = U g j

def solve (S : Scheme V) (U : (Key V → E) → Key V → E) (j : Key V) :=
  U^[S.rank j+1] 0 j

omit [Zero E] in
theorem Determined.stable (hu : S.Determined U) (n : ℕ) (j : Key V) (hj : S.rank j < n)
    (f g : Key V → E) : U^[n] f j = U^[n] g j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact hu _ _ _ (fun i hi => ih _ (by omega))

theorem Determined.solution (hu : S.Determined U) (j : Key V) :
    S.solve U j = U (S.solve U) j := by
  unfold solve
  rw [Function.iterate_succ_apply']
  apply hu
  intro i hi
  let n := S.rank j - (S.rank i + 1)
  have hn : S.rank j = S.rank i + 1 + n := by unfold n; omega
  rw [hn,Function.iterate_add_apply]
  exact hu.stable _ i (by omega) _ _

theorem Determined.unique (hu : S.Determined U) (hx : ∀ j, X j = U X j) :
    X = S.solve U := by
  have hs (n : ℕ) : U^[n] X = X := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; exact (funext hx).symm
  funext j
  exact (congrFun (hs (S.rank j+1)).symm j).trans (hu.stable _ j (by omega) _ _)

end Scheme

end LinearCycles.ListChoice
end
