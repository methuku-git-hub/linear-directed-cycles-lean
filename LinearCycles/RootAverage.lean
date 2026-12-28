module

public import LinearCycles.RootFactor

/-! Average the reverse and forward factors over the translating automorphism, then charge the choice of cut. -/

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
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}
variable {offset : I → ℕ} {a₄ : I}
variable {qL qR : ℝ}

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : RootFactor ht e p w i j U P Q qL qR)
include s h

theorem RootFactor.average (v : V) (a : Fin (p.radius+3)) :
    Fintype.card V * (flat (Aut X)).mean (fun g => ∑ b,
      forwardPay ht e w (fun _ => 1) i g (endsAt ht e b P) * oneSlot ht e p w a b v) ≤ qL := by
  rw [Law.sum,Finset.mul_sum]
  simp only [Law.scale_right,← mul_assoc,mean_end ht e w h.covL]
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (h.left b)
    (oneSlot_nn ht e p w a b v)).trans ?_
  rw [← Finset.mul_sum,s.slot_col,mul_one]

theorem RootFactor.stationary (hi : 0 < i) (he : i+1+j = R) (v : V) (a : Fin (p.radius+3)) :
    Fintype.card V * (baseLaw ht e p R w).mean (fun z =>
      rootedAt ht e p U v i a z.1 (List.ofFn z.2)) ≤ 8*(R:ℝ)^C*(qL*qR) := by
  let D := model ht e p w
  let Y := fun g => ∑ b, forwardPay ht e w (fun _ => 1) i g (endsAt ht e b P) *
    oneSlot ht e p w a b v
  have hh (g : Aut X) : (D.terminalLaw R).mean (fun z =>
      rootedAt ht e p U v i a g (List.ofFn z)) ≤ 8*(R:ℝ)^C * (qR * Y g) :=
    (s.three_bound he hi (by omega) (F := rootedAt ht e p U v i a g)
      (fun x => mul_nonneg (h.nn g x) (atVertex_unit _ _).1)).trans
      (mul_le_mul_of_nonneg_left (h.three v a g) (by positivity))
  rw [baseLaw,translate_mean]
  refine (mul_le_mul_of_nonneg_left ((flat (Aut X)).mono hh) (Nat.cast_nonneg _)).trans ?_
  rw [Law.scale,Law.scale,mul_left_comm (Fintype.card V:ℝ),mul_left_comm (Fintype.card V:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (h.average s v a) h.nonneg).trans_eq (mul_comm _ _)) (by positivity)

theorem RootFactor.cut (hc : c.left < R) (hi : 0 < i) (he : i+1+j = R)
    (v : V) (a : Fin (p.radius+3)) :
    Fintype.card V * (stationLaw ht e p R c w).mean (fun o =>
      rootedAt ht e p U v i a o.1 (List.ofFn o.2.2)) ≤ 8*(R:ℝ)^(C+1)*(qL*qR) := by
  have hh := cut_charge ht e p w hc (fun g z => rootedAt ht e p U v i a g (List.ofFn z))
    (fun g z => mul_nonneg (h.nn g _) (atVertex_unit _ _).1)
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,pow_succ]
  exact (mul_le_mul_of_nonneg_left (h.stationary s hi he v a) (Nat.cast_nonneg _)).trans_eq (by ring)

end LinearCycles.Pieces
end
