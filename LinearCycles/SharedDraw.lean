module

public import LinearCycles.DrawCoordinates

/-! Two observations share one coordinate. After conditioning on it their remaining two coordinates on each side are independent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open Finset Law
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (i j k l m : ι)

theorem shared_draw (h₁ : i ∉ ({j,k,l,m} : Finset ι)) (h₂ : j ≠ k) (h₃ : l ≠ m)
    (h₄ : Disjoint ({j,k} : Finset ι) {l,m})
    (F : Ω i → Ω j → Ω k → ℝ) (G : Ω i → Ω l → Ω m → ℝ) :
    (independent P).mean (fun x => F (x i) (x j) (x k) * G (x i) (x l) (x m)) =
      (P i).mean (fun a => (P j).mean (fun b => (P k).mean (F a b)) *
                           (P l).mean (fun b => (P m).mean (G a b))) := by
  rw [← total_mean P {i},← coordinate_mean P i]
  refine Law.congr _ fun x _ => ?_
  have hf : Depends {j,k} (fun y : ∀ i, Ω i => F (x i) (y j) (y k)) := by
    intro y z h
    dsimp only
    rw [h j (by simp),h k (by simp)]
  have hg : Depends {l,m} (fun y : ∀ i, Ω i => G (x i) (y l) (y m)) := by
    intro y z h
    dsimp only
    rw [h l (by simp),h m (by simp)]
  have hd : Depends {j,k,l,m} (fun y : ∀ i, Ω i => F (x i) (y j) (y k) * G (x i) (y l) (y m)) := by
    intro y z h
    dsimp only
    rw [h j (by simp),h k (by simp),h l (by simp),h m (by simp)]
  rw [← two_draws P j k h₂ (F (x i)),← two_draws P l m h₃ (G (x i)),
    ← independent_mul P _ hf hg h₄,← disjoint_mean P {i} x hd (by simpa using h₁)]
  refine Law.congr _ fun y hy => ?_
  rw [← reveal_support P {i} x y hy i (mem_singleton_self _)]

end LinearCycles.Sampling
end
