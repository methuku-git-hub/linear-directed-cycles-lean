module

public import LinearCycles.RetainedTools

/-! Split a retained word and read the two parts separately, allowing either part to be empty. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {l : ℕ} {ε : ℝ}

omit [Fintype V] in
theorem kept_parts (hb : D.Before ε n) (he : ε ≤ 1/2)
    (hk : k < n) (hl : l ≤ k) {F : List A → List A → ℝ} (hf : ∀ x y, 0 ≤ F x y) :
    D.keptAvg k (fun x => F (x.take l) (x.drop l)) ≤
      2 * D.keptAvg l (fun x => D.keptAvg (k-l) (F x)) := by
  have hh := D.kept_split hb he (by omega : l+(k-l) < n)
    (fun x => hf (x.take l) (x.drop l))
  rw [Nat.add_sub_of_le hl] at hh
  refine hh.trans_eq (congrArg ((2:ℝ) * ·) (D.kept_congr ?_))
  intro x hx
  refine D.kept_congr fun y _ => ?_
  rw [← hx,List.take_left,List.drop_left]

omit [Fintype V] in
theorem kept_sum_right {I : Type} (n : ℕ) (s : Finset I) (F : List A → I → ℝ) :
    D.keptAvg n (fun x => ∑ i ∈ s, F x i) = ∑ i ∈ s, D.keptAvg n (fun x => F x i) :=
  D.kept_sum n s (fun i x => F x i)

end LinearCycles.Intervals.Model
end
