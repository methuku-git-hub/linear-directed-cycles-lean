module

public import LinearCycles.FramePrediction

/-! Reserve one extra letter between comparison positions. Later tests then ignore the letter carrying the new coordinate frame. -/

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
variable {s : Equiv.Perm A} {v : Equiv.Perm V}

omit [Fintype V] in
theorem rotated_comparison (hp : 0 < D.referenceMass n k) (hk : k ≤ n)
    (hs : ∀ i ∈ S, i+1 < k) (h : Adapted W F (range (L+1)) T)
    (hsub : S ⊆ range (L+1))
    (hsym : D.Preserves v s)
    (hw : ∀ i ∈ S, ∀ x y : List A, x.drop (i+1) = turn s (y.drop (i+1)) → W i x = W i y) :
    ReverseComparison (D.referenceLaw hp) (D.rotated k s W F) (recorded k W F) S (T+1) := by
  constructor
  · intro i hi z
    have hn := h.w i (hsub hi) ((List.ofFn z).take k)
    have hl : 0 < (turn s (part (List.ofFn z) (i+1) k)).length := by
      rw [turn_length,part_length _ _ (by simpa using hk)]
      exact Nat.sub_pos_of_lt (hs i hi)
    exact ⟨mul_nonneg hn.1 (D.prediction_nonneg _ (fun x => (h.v i (hsub hi) x).1) _),
      (mul_le_of_le_one_right hn.1
        (D.prediction_le (Nat.succ_pos i) (fun x => (h.v i (hsub hi) x).2) hl)).trans hn.2⟩
  · intro i hi z
    have hn := h.w i (hsub hi) ((List.ofFn z).take k)
    have hl := h.v i (hsub hi) ((List.ofFn z).take k)
    exact ⟨mul_nonneg hn.1 hl.1,(mul_le_of_le_one_right hn.1 hl.2).trans hn.2⟩
  intro i hi f hn hf
  have he (u v : Fin n → A)
      (hu : part (List.ofFn u) (i+1+1) k = part (List.ofFn v) (i+1+1) k) : f u = f v := by
    apply hf
    intro j hj hij
    have hnext : i+1 ∈ range (L+1) := mem_range.mpr (by have := mem_range.mp (hsub hj); omega)
    have hv : part (List.ofFn u) (j+1) k = part (List.ofFn v) (j+1) k :=
      drop_farther hu (by omega)
    unfold rotated recorded
    rw [hv,h.suffix j (hsub hj) _ _ hv,h.farther (i+1) hnext j (hsub hj) (by omega) _ _ hu]
    exact ⟨rfl,rfl⟩
  obtain ⟨g,hg,he'⟩ := factor_test (fun z : Fin n → A => part (List.ofFn z) (i+1+1) k) f hn he
  obtain ⟨a,_,_⟩ := exists_ne_zero_of_sum_ne_zero (D.law.norm.trans_ne (by norm_num))
  let P (y : List A) := List.replicate (i+1) a ++ y
  have hd (y : List A) : (P y).drop (i+1) = y := by simp [P]
  refine D.rotated_test hp (hs i hi) hk hsym (fun x => (h.v i (hsub hi) x).1) f
    (fun y => W i (P y) * g (y.drop 1)) (fun y => mul_nonneg (h.w i (hsub hi) _).1 (hg _)) ?_ ?_
  · intro z
    rw [he',h.suffix i (hsub hi) _ _ (hd (part (List.ofFn z) (i+1) k)).symm]
    simp only [part,List.drop_drop]
  intro y _
  rw [hw i hi (P (turn s y)) (P y) (by rw [hd,hd])]
  cases y <;> rfl

end LinearCycles.Intervals.Model
end
