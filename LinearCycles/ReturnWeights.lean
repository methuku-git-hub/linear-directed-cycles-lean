module

public import LinearCycles.ItineraryProduct

/-! Weighted counts for one site. A return can have a long stretch before the second visit, after the first visit, or in a constituent strictly between them. The addition rules preserve the order of these witnesses. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

@[ext] structure Counts where
  seen : ℝ
  wide : ℝ
  front : ℝ
  back : ℝ
  cost : ℝ
  seen_nn : 0 ≤ seen
  wide_nn : 0 ≤ wide
  front_nn : 0 ≤ front
  back_nn : 0 ≤ back
  cost_nn : 0 ≤ cost

namespace Counts

def empty : Counts := ⟨0,0,0,0,0,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

def add (x y : Counts) : Counts where
  seen := x.seen + y.seen
  wide := x.wide + y.wide
  front := x.front + y.front + x.wide*y.seen
  back := x.back + y.back + x.seen*y.wide
  cost := x.cost + y.cost + x.back*y.seen + x.seen*y.front
  seen_nn := add_nonneg x.seen_nn y.seen_nn
  wide_nn := add_nonneg x.wide_nn y.wide_nn
  front_nn := add_nonneg (add_nonneg x.front_nn y.front_nn) (mul_nonneg x.wide_nn y.seen_nn)
  back_nn := add_nonneg (add_nonneg x.back_nn y.back_nn) (mul_nonneg x.seen_nn y.wide_nn)
  cost_nn := add_nonneg (add_nonneg (add_nonneg x.cost_nn y.cost_nn)
    (mul_nonneg x.back_nn y.seen_nn)) (mul_nonneg x.seen_nn y.front_nn)

@[simp] theorem empty_add (x : Counts) : empty.add x = x := by ext <;> simp [add,empty]
@[simp] theorem add_empty (x : Counts) : x.add empty = x := by ext <;> simp [add,empty]

theorem assoc (x y z : Counts) : (x.add y).add z = x.add (y.add z) := by
  ext <;> simp only [add] <;> ring

end Counts

def count (f : Y → Counts) (l : List Y) := l.foldr (fun a r => (f a).add r) Counts.empty

@[simp] theorem count_one (f : Y → Counts) (y : Y) : count f [y] = f y := Counts.add_empty _

theorem count_append (f : Y → Counts) (l m : List Y) :
    count f (l ++ m) = (count f l).add (count f m) := by
  induction l with
  | nil => exact (Counts.empty_add _).symm
  | cons a l ih =>
    change (f a).add (count f (l ++ m)) = ((f a).add (count f l)).add (count f m)
    rw [ih,Counts.assoc]

def test (s : Itinerary X K Y) (f : Y → Counts) (z : s.Ω) := count f (s.parts z)

theorem test_append (s : Itinerary X K Y) (t : Itinerary X L Y) (f : Y → Counts)
    (z : V × s.Ω × t.Ω) :
    test (s.append t) f z = (test s f z.2.1).add (test t f z.2.2) :=
  count_append _ _ _

end Returns
end LinearCycles.Sampling
end
