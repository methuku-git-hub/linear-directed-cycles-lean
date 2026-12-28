module

public import LinearCycles.CommonFuture

/-! Iterated expectation for three distinct coordinates. The coordinate types may differ, as for the two arc choices and a turn seed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open Finset Law
open scoped Classical



variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (i j k : ι)

theorem two_draws (hd : i ≠ j) (F : Ω i → Ω j → ℝ) :
    (independent P).mean (fun x => F (x i) (x j)) = (P i).mean (fun a => (P j).mean (F a)) := by
  rw [← total_mean P {i},← coordinate_mean P i]
  refine Law.congr _ fun x _ => ?_
  have hj : Depends {j} (fun y : ∀ i, Ω i => F (x i) (y j)) :=
    fun _ _ h => congrArg _ (h j (mem_singleton_self _))
  rw [← coordinate_mean P j (F (x i)),← disjoint_mean P {i} x hj (by simp [hd])]
  refine Law.congr _ fun y hy => ?_
  rw [← reveal_support P {i} x y hy i (mem_singleton_self _)]

theorem three_draws (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Ω i → Ω j → Ω k → ℝ) :
    (independent P).mean (fun x => F (x i) (x j) (x k)) =
    (P i).mean (fun a => (P j).mean (fun b => (P k).mean (F a b))) := by
  rw [← total_mean P {i},← coordinate_mean P i]
  refine Law.congr _ fun x _ => ?_
  have hj : Depends {j,k} (fun y : ∀ i, Ω i => F (x i) (y j) (y k)) := by
    intro y z h
    dsimp only
    rw [h j (by simp),h k (by simp)]
  rw [← two_draws P j k hjk (F (x i)),← disjoint_mean P {i} x hj (by simp [hij,hik])]
  refine Law.congr _ fun y hy => ?_
  rw [← reveal_support P {i} x y hy i (mem_singleton_self _)]

end LinearCycles.Sampling
end
