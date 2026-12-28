module

public import LinearCycles.AdaptedTests

/-! The tilt at the initial cut uses only the future. The predecessor test uses at most T earlier letters. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Intervals Intervals.Model
variable {A : Type} {Y : List A → ℕ → ℝ} {h T k : ℕ} {b : ℝ}

def ReadsRight (Y : List A → ℕ → ℝ) :=
  ∀ i, ∀ x y : List A, x.drop (i+1) = y.drop (i+1) → Y x i = Y y i

def missing (Y : List A → ℕ → ℝ) (h T : ℕ) (b : ℝ) (i : ℕ) (x : List A) : ℝ :=
  if prior (Y x) h T b i then 0 else 1

variable (r : ReadsRight Y)
include r

theorem ReadsRight.after {x y : List A} (he : x.drop (i+1) = y.drop (i+1)) (hi : i ≤ j) :
    Y x j = Y y j := r _ _ _ (drop_farther he hi)

theorem ReadsRight.minimum {x y : List A} (he : x.drop (i+1) = y.drop (i+1)) (hi : i ≤ L) :
    suffixMin (Y x) L i = suffixMin (Y y) L i := by
  rw [suffixMin,suffixMin,dite_eq_left hi,dite_eq_left hi]
  exact inf'_congr _ rfl fun j hj => r.after he (mem_Icc.mp hj).1

theorem ReadsRight.prior_iff {x y : List A} (he : x.drop (i+1) = y.drop (i+1)) (hi : i+T ≤ j) :
    prior (Y x) h T b j ↔ prior (Y y) h T b j := by
  unfold prior
  apply exists_congr
  intro l
  by_cases hl : j < l+T
  · rw [r.after he (by omega : i ≤ l),r.after he (by omega : i ≤ j)]
  simp [hl]

theorem ReadsRight.adapted (L h T : ℕ) (b : ℝ) (hd : 0 < d) :
    Adapted (W Y L d) (missing Y h T b) (range (L+1)) T := by
  refine ⟨fun _ _ _ => ⟨(weight_pos _ _ _ _).le,weight_le _ _ _ hd⟩,?_,?_,?_⟩
  · intro i _ x
    unfold missing
    split <;> norm_num
  · intro i hi x y he
    unfold W weight
    rw [r.minimum he (Nat.le_of_lt_succ (mem_range.mp hi)),r i x y he]
  intro i _ j _ hij x y he
  unfold missing
  rw [r.prior_iff he hij]

end LinearCycles.Cuts
end
