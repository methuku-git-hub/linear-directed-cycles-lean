module

public import LinearCycles.WitnessSum

/-! A common positive rate for the conditional and stationary overlap estimates. Its choice precedes the vertex set, graph, walk horizon, terminal length and comparison list. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}
open Tests
variable {a₁ : Place p} {z₀' : TransCut X p R c}

structure MomentRate (α B ω : ℝ) (u C : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  nonneg : 0 ≤ B
  range : 0 < ω ∧ ω ≤ 1
  choice : ∃ K, shortEnd u+2 ≤ K ∧ SufficientWait (u^60) (1/400) B K ∧
    SufficientWait (u^60) (freeRate α) B K ∧ t = stationRate (overlapRate (u^60) K ω B) C

theorem moment_rate (ha : 0 < α) (hb : 0 ≤ B) (hω : 0 < ω) (hω' : ω ≤ 1) (u C : ℕ) :
    ∃ t, MomentRate α B ω u C t := by
  obtain ⟨k,hk,hh⟩ := sufficient_wait (u^60) (by norm_num : (0:ℝ) < 1/400) B (shortEnd u+2)
  obtain ⟨K,hK,he⟩ := sufficient_wait (u^60) (freeRate_pos ha) B k
  refine ⟨_,stationRate_pos (overlapRate_pos (u^60) he.1 hω hb) C,hb,⟨hω,hω'⟩,K,hk.trans hK,
    ⟨he.1,hh.2.trans ?_⟩,he,rfl⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (by norm_num)

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (ht' : MomentRate α B ω u C t) (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B)
include s ht' hv

theorem CoreClass.overlap_moment (h : CoreClass ht e p R c w C n (i,j) A)
    (hf : FitsCore R c (i,j)) (g : Aut X) :
    classMean (cutLaw ht e p R c w) A
      (fun o => exp (t * overlapSum (walkMetric ht e p w) ω U₀ z₁
        (coreSlots p R i j) (coreMap ht e g o))) ≤ 12 := by
  obtain ⟨K,_,hk,_,he⟩ := ht'.choice
  rw [← s.plan.radius] at hk he
  refine le_trans (class_mono ?_) (h.moment s hf hv ht'.nonneg hk ht'.range.1 ht'.range.2 g)
  intro o _
  rw [he,exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (stationRate_le (overlapRate_pos _ hk.1 ht'.range.1 ht'.nonneg).le _)
    (sum_nonneg fun _ _ => softHits_nn _ _ _ _ _)

theorem Selected.stationary_moment (hc : c.left < R) (hr : 4*(p.radius+3)^2 ≤ R)
    (v : V) (Y : TransCut X p R c → Finset (Place p))
    (hy : ∀ o, Y o ⊆ coreSlots p R 1 0) :
    (stationLaw ht e p R c w).mean (fun o =>
      if ∃ a ∈ Y o, stationSlots ht e o a = v then
        exp (t * overlapSum (walkMetric ht e p w) ω U₀ z₁ (Y o) (stationSlots ht e o))
      else 0) ≤ (R:ℝ)^2 / Fintype.card V := by
  obtain ⟨K,hl,_,hk,he⟩ := ht'.choice
  rw [← s.plan.radius] at hk he
  have h := s.witness_control hv ht'.range.1 ht'.range.2 ht'.nonneg hk hl
  let _ : Nonempty V := ⟨e⟩
  rw [he,le_div_iff₀' (by positivity : 0 < (Fintype.card V:ℝ))]
  exact h.sum s hc (softHits_nn _ _ _ _) (overlapRate_pos _ hk.1 ht'.range.1 ht'.nonneg).le hr v Y hy

end LinearCycles.Pieces
end
