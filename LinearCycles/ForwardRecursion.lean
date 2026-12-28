module

public import LinearCycles.ProperFactors

/-! A family of tests determined by all strictly shorter tests is well-defined,
including at lengths where the stopping rule will no longer use it. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {T : (List A → ℝ) → List A → ℝ}

def Causal (T : (List A → ℝ) → List A → ℝ) :=
  ∀ x f g, (∀ y, y.length < x.length → f y = g y) → T f x = T g x

def solve (T : (List A → ℝ) → List A → ℝ) (x : List A) :=
  T^[x.length+1] (fun _ => 1) x

theorem Causal.stable (h : Causal T) (n : ℕ) (x : List A) (hx : x.length < n) (f g : List A → ℝ) :
    T^[n] f x = T^[n] g x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h _ _ _ (fun y hy => ih _ (by omega))

theorem Causal.solution (h : Causal T) (x : List A) : solve T x = T (solve T) x := by
  unfold solve
  rw [Function.iterate_succ_apply']
  apply h
  intro y hy
  let n := x.length - (y.length+1)
  have hn : x.length = y.length + 1 + n := by unfold n; omega
  rw [hn,Function.iterate_add_apply]
  exact h.stable _ y (by omega) _ _

theorem Causal.unique (h : Causal T) {f : List A → ℝ} (hf : ∀ x, f x = T f x) :
    f = solve T := by
  have hs (n : ℕ) : T^[n] f = f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; exact (funext hf).symm
  funext x
  exact (congrFun (hs (x.length+1)).symm x).trans (h.stable _ x (by omega) _ _)

end LinearCycles.Intervals
end
