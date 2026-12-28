module

public import LinearCycles.RetainedMean

/-! Dominate a random word by a finite sum of normalized retained laws. The coefficients are upper bounds for subprobabilities, with no conditioning on the observed length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {U : Finset ℕ} {r : ℕ → ℝ} {G : Ω → List A}

def Envelope (P : Law Ω) (G : Ω → List A) (U : Finset ℕ) (r : ℕ → ℝ) :=
  ∀ F : List A → ℝ, (∀ x, 0 ≤ F x) →
    P.mean (fun z => F (G z)) ≤ ∑ m ∈ U, r m * D.keptAvg m F

omit [Fintype V] in
theorem empty_envelope (P : Law Ω) : D.Envelope P (fun _ => []) {0} (fun _ => 1) := by
  intro F _
  rw [P.mean_const,sum_singleton,one_mul]
  have hp : 0 < D.sigma 0 := by simp [sigma,total_zero]
  refine le_of_eq (Eq.trans (D.kept_const hp (F [])).symm (D.kept_congr ?_))
  intro x hx
  rw [List.length_eq_zero_iff.mp hx]

omit [Fintype V] in
theorem kept_turn {s : Equiv.Perm A} {v : Equiv.Perm V} (hs : D.Preserves v s)
    (n : ℕ) (F : List A → ℝ) : D.keptAvg n (fun x => F (turn s x)) = D.keptAvg n F := by
  unfold keptAvg
  rw [← turn_avg s D.law hs.raw _ (fun x => weight D.test x * F x)]
  simp only [turn_weight _ hs.test]

variable {D}
omit [Fintype V] in
theorem Envelope.turn {s : Equiv.Perm A} {v : Equiv.Perm V} (h : D.Envelope P G U r)
    (hs : D.Preserves v s) : D.Envelope P (fun z => Intervals.turn s (G z)) U r := by
  intro F hF
  have hh := h (fun x => F (Intervals.turn s x)) (fun _ => hF _)
  simp_rw [D.kept_turn hs] at hh
  exact hh

omit [Fintype V] in
theorem Envelope.read (h : D.Envelope P G U r) (F : ℕ → List A → ℝ)
    (hn : ∀ m x, 0 ≤ F m x) :
    P.mean (fun z => F (G z).length (G z)) ≤ ∑ m ∈ U, r m * D.keptAvg m (F m) := by
  refine (h (fun x => F x.length x) (fun _ => hn _ _)).trans_eq ?_
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (D.kept_congr fun x hx => by rw [hx])

end LinearCycles.Intervals.Model
end
