module

public import LinearCycles.KeptSides

/-! Balanced sides give a symmetric lower bound. Even after removing a graph of sufficiently small maximum degree, every oversized rectangle contains an edge. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}
variable {A B T : Finset E}

def EqualSides (src dst : E → V) (T : Finset E) :=
  ∀ v, (side src dst T false v).card = (side src dst T true v).card

def Expands (src dst : E → V) (T : Finset E) (O : Finset (Cell E)) (K : ℝ) :=
  ∀ v A B, A ⊆ side src dst T false v → B ⊆ side src dst T true v →
    (side src dst T true v).card < A.card+B.card →
    K * (min A.card B.card:ℕ) / 10 ≤ ((rect O false A B).card:ℝ)

def Meets (src dst : E → V) (T : Finset E) (O : Finset (Cell E)) :=
  ∀ v A B, A ⊆ side src dst T false v → B ⊆ side src dst T true v →
    (side src dst T true v).card < A.card+B.card → (rect O false A B).Nonempty

theorem Clean.expands {w : Wiring src m₀}
    (h : Clean (adjacent src dst) O (reason w O F K) K (2*tiny D) S)
    (ht : Retains S T m₀) (he : EqualSides src dst T)
    (ho : O ⊆ cells src dst) (hd : 1 ≤ 2*tiny D) (hk : 0 ≤ K)
    (hl : Large src dst O K D) (hg : Degree src dst m₀ D) (hu : LocalSize src dst D S) :
    Expands src dst T (O \ F) K := by
  intro v A B hA hB hs
  rcases le_total A.card B.card with ha|ha
  · rw [min_eq_left ha]
    exact h.rect_smaller ht ho hd hk hl hg hu hA hB hs ha
  rw [min_eq_right ha,← flip_rect _ false]
  refine h.rect_smaller ht ho hd hk hl hg hu hB hA ?_ ha
  change (side src dst T false v).card < B.card + A.card
  rw [he,add_comm]
  exact hs

omit [Fintype E] in
theorem thin_remove (hf : ∀ b x, ((lineAt F b x).card:ℝ) ≤ D) :
    ((rect F false A B).card:ℝ) ≤ D * (min A.card B.card:ℕ) := by
  rcases le_total A.card B.card with ha|ha
  · rw [min_eq_left ha]
    exact rect_bound fun x _ => hf false x
  rw [min_eq_right ha,← flip_rect _ false]
  exact rect_bound fun x _ => hf true x

omit [Fintype E] in
theorem Expands.meets (h : Expands src dst T O K) (he : EqualSides src dst T)
    (hd : D < K/10) (hf : ∀ b x, ((lineAt F b x).card:ℝ) ≤ D) :
    Meets src dst T (O \ F) := by
  intro v A B hA hB hs
  have hu := h v A B hA hB hs
  have hl := card_le_card hA
  rw [he] at hl
  have hr := card_le_card hB
  have hp : (0:ℝ) < (min A.card B.card:ℕ) := Nat.cast_pos.mpr (by omega)
  have hh := mul_lt_mul_of_pos_right hd hp
  apply card_pos.mp
  apply Nat.cast_pos (α := ℝ) |>.mp
  linarith only [hu,hh,rect_sub O F false A B,thin_remove (A := A) (B := B) hf]

end LinearCycles.Cascade
end
