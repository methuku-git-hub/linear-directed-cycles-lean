module

public import LinearCycles.Contribution

/-! The decoder is independent of the cut. A token stores a rounded
level, a majority bit and an optional center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]

abbrev Token (V : Type) (F : ℕ) := Fin (F+1) × Bool × Option V
abbrev Code (V : Type) (F : ℕ) := V → Option (Token V F)

structure Decoder (V : Type) where
  h : V → V → ℝ
  f : V → V → ℝ
  r : V → V → V → ℝ

variable (D : Decoder V) {F : ℕ}

def sites (C : Code V F) := univ.filter fun a => C a ≠ none

def readX (C : Code V F) (v : V) :=
  ∑ a, match C a with
       | none => 0
       | some (l,_,_) => weight (value F l.val) (D.h v a)

def readY (C : Code V F) (v : V) :=
  ∑ a, match C a with
       | none => 0
       | some (l,d,o) =>
         let B := value F l.val
         Y (d = true) (weight B (D.h v a)) (signal B (D.h v a) (D.f a) (D.r v a)) (some o)

def marked (L : ℝ) (C : Code V F) (v : V) := L/2 ≤ readX D C v
def score (C : Code V F) (v : V) := readY D C v / readX D C v

variable (m : V → Minority V) (hF : 0 < F) (E : V → Prop) (x : V → Draw V)

def encode (hF : 0 < F) (E : V → Prop) (x : V → Draw V) : Code V F := fun a =>
  (x a).map (fun j => (⟨(m a).index F (E a),Nat.lt_succ_of_le ((m a).rounded F hF (E a)).1⟩,
    decide (m a).d,j))

theorem site_iff (a : V) : a ∈ sites (encode m hF E x) ↔ x a ≠ none := by
  simp [sites,encode]

theorem record_size :
    ((sites (encode m hF E x)).card : ℝ) = ∑ a, present (x a) := by
  rw [← nsmul_one (A := ℝ) (sites (encode m hF E x)).card,← sum_const,sites,sum_filter]
  apply sum_congr rfl
  intro a _
  cases hx : x a <;> simp [present,encode,hx]

def coeff (F : ℕ) (E : V → Prop) (v a : V) := weight ((m a).mass F (E a)) (D.h v a)
def vector (F : ℕ) (E : V → Prop) (v a : V) :=
  signal ((m a).mass F (E a)) (D.h v a) (D.f a) (D.r v a)

theorem decode_X (v : V) :
    readX D (encode m hF E x) v = obs (xTest (coeff D m F E) v) x := by
  apply sum_congr rfl
  intro a _
  cases hx : x a <;> simp [xTest,W,present,encode,hx,coeff,Minority.mass]

theorem decode_Y (v : V) :
    readY D (encode m hF E x) v =
      obs (yTest (fun a => (m a).d) (coeff D m F E) (vector D m F E) v) x := by
  apply sum_congr rfl
  intro a _
  cases hx : x a <;> simp [yTest,Y,W,U,present,encode,hx,coeff,vector,Minority.mass]

theorem nearby {C : Code V F} {v : V} {L : ℝ} (hL : 0 < L) (h : marked D L C v) :
    ∃ a ∈ sites C, D.h v a ≠ 0 := by
  by_contra! he
  have hx : readX D C v = 0 := by
    apply sum_eq_zero
    intro a _
    cases ha : C a with
    | none => rfl
    | some y =>
      have h₀ := he a (mem_filter.mpr ⟨mem_univ _,by simp [ha]⟩)
      simp [h₀,weight]
  unfold marked at h
  linarith

end LinearCycles.Record
end
