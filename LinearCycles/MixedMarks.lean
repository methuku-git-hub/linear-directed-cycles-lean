module

public import LinearCycles.StationaryMarks

/-! Keep prescribed slots while taking the exponential moment at half the rate. A pointwise quadratic bound suffices for both kinds of averages. -/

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
variable {θ : ℝ} {I' : Type} {U' : Finset I'} {z' : I' → V}
variable {Y : TransCut X p R c → Finset (Place p)}

theorem mark_mix {a b t x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) :
    b * (a * exp (t/2 * x)) ≤ b^2 * exp (t*x) + a := by
  let y := b * exp (t/2 * x)
  have hy : 0 ≤ y := mul_nonneg hb (exp_pos _).le
  have he : b^2 * exp (t*x) = y^2 := by
    unfold y
    rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(t/2*x) = t*x by push_cast; ring]
  rw [he,mul_left_comm]
  change a*y ≤ y^2+a
  by_cases h : y ≤ 1
  · exact (mul_le_of_le_one_right ha h).trans (le_add_of_nonneg_left (sq_nonneg y))
  exact (mul_le_of_le_one_left hy ha').trans ((le_self_pow₀ (not_le.mp h).le (by decide : (2:ℕ) ≠ 0)).trans
    (le_add_of_nonneg_right ha))

theorem mark_price {a b q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ b^4)
    (h : a^2 ≤ 4*q^k) : a ≤ 2*(b^k)^2 := by
  have hh := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' k) (by norm_num))
  rw [← pow_mul,mul_comm (4:ℕ),pow_mul] at hh
  nlinarith [sq_nonneg (b^k)]

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (ht' : MomentRate α B ω u C t) (hv : LinearVisits (walkMetric ht e p w) U' z' B)
include s ht' hv

theorem CoreClass.mixed_marks (h : CoreClass ht e p R c w C n (i,j) A)
    (hf : FitsCore R c (i,j)) (slotNo : I → Fin (p.radius+3)) (label : I → V) (g : Aut X)
    (hd : 1 ≤ D) (hs : Apart U₀ pos D)
    (hp : ∀ a ∈ U₀, i+D ≤ pos a ∧ pos a+1+D ≤ R-j)
    (hθ : 0 < θ) (hq : labelPrice p.radius α D ≤ θ^4) :
    classMean (cutLaw ht e p R c w) A (fun o => classMarks ht e U₀ pos slotNo label g o *
      exp (t/2 * overlapSum (walkMetric ht e p w) ω U' z' (coreSlots p R i j)
        (coreMap ht e g o))) ≤ 14*θ^U₀.card := by
  let P := cutLaw ht e p R c w
  let b := θ^U₀.card
  have hb : 0 < b := pow_pos hθ _
  have hh := mark_price (labelPrice_pos _ _ _).le hq (h.joint_marks s hf slotNo label g hd hs hp)
  have hm := h.overlap_moment s ht' hv hf g
  apply le_of_mul_le_mul_left _ hb
  rw [← class_scale]
  refine le_trans (class_mono fun o _ => mark_mix
    (markedAt_unit _ _ _ _ _ _ _ _ _).1 (markedAt_unit _ _ _ _ _ _ _ _ _).2 hb.le) ?_
  rw [class_add,class_scale]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg b)) hh).trans_eq (by unfold b; ring)

end LinearCycles.Pieces
end
