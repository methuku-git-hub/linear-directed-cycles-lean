module

public import LinearCycles.ThreeEndpoints

/-! Changing the initial coordinate frame. Only the first increment is
transformed. An interval is either unchanged or transformed in the same way. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} (s : Equiv.Perm A) {x : List A} {f : List A → ℝ}

def turn (s : Equiv.Perm A) : List A → List A
  | [] => []
  | a::t => s a :: t

@[simp] theorem turn_length (x : List A) : (turn s x).length = x.length := by
  cases x <;> rfl

theorem turn_part (a b : ℕ) (x : List A) :
    part (turn s x) a b = if a = 0 then turn s (part x a b) else part x a b := by
  cases x <;> cases a <;> cases b <;> rfl

theorem turn_strict (h : ∀ y, y.length < x.length → f (turn s y) = f y) :
    strict f (turn s x) = strict f x := by
  unfold strict internal
  rw [turn_length]
  refine prod_congr rfl fun i hi => ?_
  rw [factors,factors,turn_part]
  split
  · exact h _ (proper_length hi)
  rfl

theorem turn_weight (h : ∀ y, f (turn s y) = f y) :
    weight f (turn s x) = weight f x := by
  unfold weight mass
  rw [turn_length]
  refine prod_congr rfl fun i _ => ?_
  rw [factors,factors,turn_part]
  split
  · exact h _
  rfl

variable [Fintype A] (P : Law A)

theorem turn_avg (hp : ∀ a, P.mass (s a) = P.mass a) (n : ℕ) (f : List A → ℝ) :
    avg P n (fun x => f (turn s x)) = avg P n f := by
  cases n with
  | zero =>
    refine avg_congr _ fun x hx => ?_
    rw [List.length_eq_zero_iff.mp hx]; rfl
  | succ n =>
    rw [add_comm,avg_append,avg_append P 1 n f,
      singleton_avg,singleton_avg]
    apply Fintype.sum_equiv s
    intro a
    rw [hp]
    rfl

end LinearCycles.Intervals
end
