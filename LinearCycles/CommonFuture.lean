module

public import LinearCycles.Histories

/-! A coupling by using the same undisclosed coordinates, and independence
of two arbitrary functions on disjoint coordinate sets. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable (S : Finset ι) {I : Finset ι} (x : ∀ i, Ω i)

theorem disjoint_nonneg {g : (∀ i, Ω i) → ℝ} (hg : Depends I g) (h0 : ∀ z, 0 ≤ g z)
    (h : Disjoint S I) : (reveal P S x).mean g = (independent P).mean g := by
  induction S using Finset.induction_on with
  | empty => rw [reveal_empty]
  | @insert i S hi ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp h
    have he := irrelevant P S x hg h0 i hi hn (x i)
    rw [Function.update_eq_self] at he
    exact he.trans (ih hd)

theorem disjoint_mean {g : (∀ i, Ω i) → ℝ} (hg : Depends I g)
    (h : Disjoint S I) : (reveal P S x).mean g = (independent P).mean g := by
  have h₁ := disjoint_nonneg P S x (g := fun y => |g y|) (I := I)
    (fun y z e => congrArg abs (hg y z e)) (fun _ => abs_nonneg _) h
  have h₂ := disjoint_nonneg P S x (g := fun y => |g y| + g y) (I := I)
    (by intro y z e; dsimp only; rw [hg y z e]) (by intro y; linarith [neg_le_abs (g y)]) h
  rw [plus,plus,h₁] at h₂
  exact add_left_cancel h₂

def pin (y : ∀ i, Ω i) (i : ι) := if i ∈ S then x i else y i

theorem common_future (f : (∀ i, Ω i) → ℝ) :
    (reveal P S x).mean f = (independent P).mean (fun y => f (pin S x y)) := by
  have h : Depends Sᶜ (fun y => f (pin S x y)) := by
    intro y z he
    apply congrArg f
    funext i
    by_cases hi : i ∈ S
    · simp [pin,hi]
    simp [pin,hi,he i (mem_compl.mpr hi)]
  rw [← disjoint_mean P S x h disjoint_compl_right]
  apply Law.congr
  intro y hy
  apply congrArg f
  funext i
  by_cases hi : i ∈ S
  · simp [pin,hi,reveal_support P S x y hy i hi]
  simp [pin,hi]

theorem independent_mul {f g : (∀ i, Ω i) → ℝ} (hf : Depends S f) (hg : Depends I g)
    (h : Disjoint S I) :
    (independent P).mean (fun y => f y * g y) =
      (independent P).mean f * (independent P).mean g := by
  rw [← total_mean P S,← scale_right]
  apply Law.congr
  intro y _
  rw [← disjoint_mean P S y hg h,← scale]
  apply Law.congr
  intro z hz
  rw [hf y z (reveal_support _ _ _ _ hz)]

theorem centered_variance {α : Type} [Fintype α] (p : Law α) (f : α → ℝ) :
    p.mean (fun x => p.mean (fun y => (f x - f y)^2)) =
      2 * p.mean (fun x => (f x - p.mean f)^2) := by
  simp only [sub_sq,plus,minus,mean_const,scale,scale_right]
  ring

theorem coordinate_mean (j : ι) (f : Ω j → ℝ) :
    (independent P).mean (fun y => f (y j)) = (P j).mean f := by
  have h : Depends (insert j ∅) (fun y => f (y j)) :=
    fun y z he => congrArg f (he j (mem_insert_self _ _))
  have he : ∀ x, (reveal P ∅ x).mean (fun y => f (y j)) = (P j).mean f := by
    intro y
    rw [restrict_mean P ∅ j (by simp) y _ h]
    simp
  have hh : Nonempty (∀ i, Ω i) := by
    by_contra! h
    have hn := (independent P).norm
    simp at hn
  simpa using he hh.some

end LinearCycles.Law
end
