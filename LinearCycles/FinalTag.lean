module

public import LinearCycles.SafeTags

/-! Setting the tag at the right end of a word leaves every earlier letter unchanged. Lift independence of the last tag from individual interval tests to their entire product. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A T : Type} {x : List (A × T)} {i j : ℕ}
    {U : Type} {f : List (A × T) → U}

def setTag (t : T) (x : List (A × T)) :=
  match x.reverse with
  | [] => []
  | a::y => y.reverse ++ [(a.1,t)]

def FreeTag (f : List (A × T) → U) :=
  ∀ x a t u, f (x++[(a,t)]) = f (x++[(a,u)])

@[simp] theorem setTag_end (x : List (A × T)) (a : A) (t u : T) :
    setTag u (x++[(a,t)]) = x++[(a,u)] := by simp [setTag]

@[simp] theorem setTag_length (x : List (A × T)) (u : T) :
    (setTag u x).length = x.length := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a _ => rcases a with ⟨a,t⟩; simp

theorem FreeTag.set (h : FreeTag f) (x : List (A × T)) (t : T) : f (setTag t x) = f x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a _ =>
    rcases a with ⟨a,u⟩
    rw [setTag_end,h x a t u]

theorem part_end (x : List (A × T)) (a : A) (t : T) (hi : i ≤ x.length) :
    part (x++[(a,t)]) i (x.length+1) = x.drop i ++ [(a,t)] := by
  rw [part,List.take_of_length_le (by simp),List.drop_append_of_le_length hi]

theorem part_same (x : List (A × T)) (a : A) (t u : T) (hj : j ≤ x.length) (i : ℕ) :
    part (x++[(a,t)]) i j = part (x++[(a,u)]) i j := by
  rw [part,part,List.take_append_of_le_length hj,List.take_append_of_le_length hj]

theorem FreeTag.interval (h : FreeTag f) (x : List (A × T)) (a : A) (t u : T)
    (hi : i < j) (hj : j ≤ x.length+1) :
    f (part (x++[(a,t)]) i j) = f (part (x++[(a,u)]) i j) := by
  by_cases hl : j ≤ x.length
  · rw [part_same x a t u hl]
  rw [show j=x.length+1 by omega,part_end _ _ _ (by omega),part_end _ _ _ (by omega),h]

theorem FreeTag.weight {f : List (A × T) → ℝ} (h : FreeTag f) :
    FreeTag (weight f) := by
  intro x a t u
  simp only [Intervals.weight,mass,List.length_append,List.length_cons,List.length_nil]
  refine prod_congr rfl fun k hk => ?_
  exact h.interval x a t u (mem_inside.mp hk).2.1 (mem_inside.mp hk).2.2

end LinearCycles.Intervals
end
