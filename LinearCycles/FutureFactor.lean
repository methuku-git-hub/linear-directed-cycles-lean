module

public import LinearCycles.PastPrediction
public import LinearCycles.ReverseTransfer

/-! A test depending only on the remaining part of the word factors through that part, including when the original test has no canonical extension. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Cuts
variable {L T i j : ℕ} {W F : ℕ → List A → ℝ} {S : Finset ℕ}

theorem factor_test {I J : Type} (g : I → J) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ i j, g i = g j → f i = f j) : ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ ∀ i, f i = u (g i) := by
  refine ⟨fun j => if h : ∃ i, g i = j then f h.choose else 0,?_,?_⟩
  · intro j
    dsimp only
    split
    · exact hf _
    exact le_rfl
  intro i
  have h : ∃ a, g a = g i := ⟨i,rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact he i _ h.choose_spec.symm

def predicted (k : ℕ) (W F : ℕ → List A → ℝ) (i : ℕ) (z : Fin n → A) :=
  W i ((List.ofFn z).take k) * D.prediction (i+1) (F i) (part (List.ofFn z) (i+1) k)

def recorded (k : ℕ) (W F : ℕ → List A → ℝ) (i : ℕ) (z : Fin n → A) :=
  W i ((List.ofFn z).take k) * F i ((List.ofFn z).take k)

omit [Fintype V] in
theorem compare_predictions (hp : 0 < D.referenceMass n k) (hi : i+1 < k) (hk : k ≤ n)
    (hF : ∀ x, 0 ≤ F i x) (f : (Fin n → A) → ℝ) (g : List A → ℝ) (hg : ∀ y, 0 ≤ g y)
    (he : ∀ z : Fin n → A, W i ((List.ofFn z).take k)*f z = g (part (List.ofFn z) (i+1) k)) :
    (D.referenceLaw hp).mean (fun z => D.predicted k W F i z * f z) ≤
      (D.referenceLaw hp).mean (fun z => recorded k W F i z * f z) := by
  have hh := D.prefix_compare hp hi.le hk
    (F := fun x => D.prediction (i+1) (F i) (x.drop (i+1))) (G := F i) (by
      intro y hy
      refine le_trans (le_of_eq (avg_congr _ ?_))
        (D.prediction_cost (Nat.succ_pos i) hF (y := y) (by omega))
      intro x hx
      rw [← hx,List.drop_left,hx]) g hg
  refine le_trans (le_of_eq (Law.congr _ ?_)) (hh.trans_eq (Law.congr _ ?_))
  all_goals
    intro z _
    rw [← he]
    simp only [predicted,recorded,part]
    ring

end LinearCycles.Intervals.Model
end
