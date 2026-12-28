module

public import LinearCycles.FutureFactor

/-! What may be tested when exposing independent words backwards. A test T places farther along cannot use the prefix being replaced now. -/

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

structure Adapted (W F : ℕ → List A → ℝ) (S : Finset ℕ) (T : ℕ) : Prop where
  w : ∀ i ∈ S, ∀ x, 0 ≤ W i x ∧ W i x ≤ 1
  v : ∀ i ∈ S, ∀ x, 0 ≤ F i x ∧ F i x ≤ 1
  suffix : ∀ i ∈ S, ∀ x y : List A, x.drop (i+1) = y.drop (i+1) → W i x = W i y
  farther : ∀ i ∈ S, ∀ j ∈ S, i+T ≤ j → ∀ x y : List A,
    x.drop (i+1) = y.drop (i+1) → F j x = F j y

omit [Fintype A] [Fintype V] in
theorem drop_farther {x y : List A} (he : x.drop (i+1) = y.drop (i+1)) (hl : i ≤ j) :
    x.drop (j+1) = y.drop (j+1) := by
  have hh := congrArg (List.drop (j-i)) he
  simpa only [List.drop_drop,show i+1+(j-i)=j+1 by omega] using hh

omit [Fintype V] in
theorem reference_comparison (hp : 0 < D.referenceMass n k) (hk : k ≤ n)
    (hs : ∀ i ∈ S, i+1 < k) (h : Adapted W F S T) :
    ReverseComparison (D.referenceLaw hp) (D.predicted k W F) (recorded k W F) S T := by
  constructor
  · intro i hi z
    have hn := h.w i hi ((List.ofFn z).take k)
    have hl : 0 < (part (List.ofFn z) (i+1) k).length := by
      rw [part_length _ _ (by simpa using hk)]
      exact Nat.sub_pos_of_lt (hs i hi)
    exact ⟨mul_nonneg hn.1 (D.prediction_nonneg _ (fun x => (h.v i hi x).1) _),
      (mul_le_of_le_one_right hn.1
        (D.prediction_le (Nat.succ_pos i) (fun x => (h.v i hi x).2) hl)).trans hn.2⟩
  · intro i hi z
    have hn := h.w i hi ((List.ofFn z).take k)
    have hl := h.v i hi ((List.ofFn z).take k)
    exact ⟨mul_nonneg hn.1 hl.1,(mul_le_of_le_one_right hn.1 hl.2).trans hn.2⟩
  intro i hi f hn hf
  have he (u v : Fin n → A) (hu : part (List.ofFn u) (i+1) k = part (List.ofFn v) (i+1) k) :
      W i ((List.ofFn u).take k)*f u = W i ((List.ofFn v).take k)*f v := by
    rw [h.suffix i hi _ _ hu]
    refine congrArg (_ * ·) (hf u v ?_)
    intro j hj hij
    have hv : part (List.ofFn u) (j+1) k = part (List.ofFn v) (j+1) k :=
      drop_farther hu (by omega)
    unfold predicted recorded
    rw [hv,h.suffix j hj _ _ hv,h.farther i hi j hj hij _ _ hu]
    exact ⟨rfl,rfl⟩
  obtain ⟨g,hg,he'⟩ := factor_test (fun z : Fin n → A => part (List.ofFn z) (i+1) k)
    _ (fun z => mul_nonneg (h.w i hi _).1 (hn z)) he
  exact D.compare_predictions hp (hs i hi) hk (fun x => (h.v i hi x).1) f g hg he'

end LinearCycles.Intervals.Model
end
