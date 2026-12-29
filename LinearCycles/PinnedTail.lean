module

public import LinearCycles.DisjointTail

/-! Fix one coordinate before applying the disjoint moment estimate. Only the remaining random coordinates must be disjoint for objects with disjoint sources. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (S : I → Finset ι)

variable [Fintype I] {g : I → (∀ i, Ω i) → ℝ} {u c : ℝ}

theorem pinned_tail (k : ι) (x : ∀ i, Ω i)
    (hn : ∀ i y, 0 ≤ g i y) (hd : ∀ i, Depends (S i) (g i))
    (hi : ∀ i j, Disjoint (U i) (U j) → Disjoint ((S i).erase k) ((S j).erase k))
    (hc : ∀ i y, ∑ j with ¬Disjoint (U i) (U j), g j y ≤ c)
    (hu : 0 < u) (hp : 0 < c) (he : (reveal P {k} x).mean (fun y => ∑ i, g i y) ≤ u/10) :
    (reveal P {k} x).prob (fun y => u ≤ ∑ i, g i y) ≤ exp (-(u/(2*c))) := by
  let f := fun i y => g i (pin {k} x y)
  have hf (i : I) : Depends ((S i).erase k) (f i) := by
    intro y z h
    apply hd i
    intro l hl
    by_cases e : l = k
    · subst l; simp [pin]
    simp [pin,e,h l (mem_erase.mpr ⟨e,hl⟩)]
  rw [common_future,Law.sum] at he
  rw [Law.prob,common_future]
  refine le_trans (Law.mono _ ?_) (disjoint_tail U P (fun i => (S i).erase k) f
    (fun i y => hn i _) hf hi hu hp he)
  intro y
  by_cases h : u ≤ ∑ i, f i y
  · have hl : large U (fun i => f i y) u c :=
      ⟨_,fun i => hn i _,fun _ => le_rfl,fun i => hc i _,h⟩
    rw [ite_eq_left hl]
    split <;> norm_num
  rw [ite_eq_right h]
  split <;> norm_num

end LinearCycles.Allocation
end
