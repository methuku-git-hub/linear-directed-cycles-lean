module

public import LinearCycles.ArcDraw

/-! The expectation of an observable at a turn on two distinct arcs.
Only the translating automorphism of the first arc is needed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {J : Arc V → V → ℝ} {p : ℝ}
  {e f : Arc V}

theorem pair_mean {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → Law A) (i j : I) (hd : i ≠ j) (F : A → A → ℝ) :
    (independent P).mean (fun x => F (x i) (x j)) =
    (P i).mean (fun a => (P j).mean (F a)) := by
  rw [← total_mean P {i},← coordinate_mean P i]
  apply Law.congr
  intro x _
  have hj : Depends {j} (fun y : I → A => F (x i) (y j)) :=
    fun y z h => congrArg _ (h j (mem_singleton_self _))
  rw [← coordinate_mean P j (F (x i)),← disjoint_mean P {i} x hj (by simp [hd])]
  apply Law.congr
  intro y hy
  rw [← reveal_support P {i} x y hy i (mem_singleton_self _)]

def weigh (X : Digraph V) (q : Turn V) (F : V → V → GroupOf X → ℝ)
    (a b : Choice X) : ℝ :=
  if ∃ d, color X d q.1 a then
    if ∃ d, color X d q.2 b then F (endpoint q.1 a) (endpoint q.2 b) (seed a) else 0
  else 0

theorem second_mean (X : Digraph V) (b : Rates p J) (q : Turn V)
    (F : V → V → GroupOf X → ℝ) (a : Choice X) :
    (arcLaw X b q.2).mean (weigh X q F a) =
      if ∃ d, color X d q.1 a then 2*p * ∑ v, J q.2 v * F (endpoint q.1 a) v (seed a)
      else 0 := by
  by_cases he : ∃ d, color X d q.1 a
  · rw [ite_eq_left he]
    unfold weigh
    simp only [ite_eq_left he]
    simpa only [Law.mean_const] using active_mean X b q.2
      (fun v _ => F (endpoint q.1 a) v (seed a))
  unfold weigh
  simp [he]

theorem both_mean (X : Digraph V) (b : Rates p J) (q : Turn V) (hd : q.1 ≠ q.2)
    (F : V → V → GroupOf X → ℝ) :
    (independent (arcLaw X b)).mean (fun x => weigh X q F (x q.1) (x q.2)) =
    4*p^2 * ∑ u, ∑ v, J q.1 u * J q.2 v * (flat (GroupOf X)).mean (F u v) := by
  rw [pair_mean _ _ _ hd (weigh X q F)]
  simp_rw [second_mean]
  rw [active_mean X b q.1 (fun u g => 2*p * ∑ v, J q.2 v * F u v g)]
  simp only [Law.scale,Law.sum]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun v _ => by ring

end LinearCycles.Tests
end
