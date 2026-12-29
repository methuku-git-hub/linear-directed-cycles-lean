module

public import LinearCycles.ConstituentScale

/-! The rooted exponential weight and every positive level have uniform opening bounds. These estimates use the actual distribution on all retained lengths. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
variable {r : ℝ} (hf : ∀ b o, 0 ≤ f b o)
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M) (hi : ∀ b o, f b o ≤ expTest v ω t U z b o)
include a ht' hv hi

theorem price_moment (i : s.Length) (h : s.long (len i.val)) :
    s.average (price v D₂ F₀ ∅ hf) i h ≤ (s.size:ℝ)^2 := by
  rw [price_average,card_empty,pow_zero,one_mul]
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e⟩)
  refine (mul_le_mul_of_nonneg_left ((s.family i).bonus_mean (s.fit i) (s.live i)
    ht' hv (fun g x => hi ⟨i,h,g,x⟩)
    (by have hh := (s.dimensions (s.live i)).smooth.fits; unfold Window.fits at hh; omega)
    (a.ample h)) hn.le).trans ?_
  rw [mul_div_cancel₀ _ hn.ne']
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (s.length_le i)) _

theorem price_positive (hl : 1 ≤ A.card) (i : s.Length) (h : s.long (len i.val)) :
    s.average (price v D₂ F₀ A hf) i h ≤ Sites.cutoff s.size (10*F₀) := by
  rw [price_average]
  exact (s.family i).positive_mean (s.fit i) (s.live i) ht' hv (fun g x => hi ⟨i,h,g,x⟩)
    (by have hh := (s.dimensions (s.live i)).smooth.fits; unfold Window.fits at hh; omega)
    (a.ample h) a.marks (s.length_le i) hl

theorem start_rows (k : s.Keys v d) : StrongStart F₀ d (charge v d D₂ hf k) := by
  let b := s.coreOf v d k
  exact b.block.strong_start (s.live _) ht' hv b.bounds a.marks a.sites (s.length_le _)
    b.frame (s.core_strong k) (hf b) (hi b)

namespace Network
variable (G : s.Network γ γ₀ τ ξ)

theorem opening_moment (d : ℕ) :
    Stage.average (G.firstEvents v d) F₀ (charge v d D₂ hf) ∅ ≤ 512 * γ₀ * s.size := by
  refine (G.price_bound hf (sq_nonneg _) (price_moment hf a ht' hv hi) d).trans_eq ?_
  have hn : 0 < (s.size:ℝ) := by linarith [G.scales.one]
  unfold arcRate
  field_simp

theorem opening_positive (hl : 1 ≤ A.card) (d : ℕ) :
    Stage.average (G.firstEvents v d) F₀ (charge v d D₂ hf) A ≤
      512 * arcRate γ₀ s.size * Sites.cutoff s.size (10*F₀) :=
  G.price_bound hf (by unfold Sites.cutoff; positivity) (price_positive hf a ht' hv hi hl) d

end Network
end Selection

end LinearCycles.Pieces
end
