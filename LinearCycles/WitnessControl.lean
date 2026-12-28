module

public import LinearCycles.FreeOverlap

/-! A single piece has uniformly bounded exponential weight. Combine this deterministic estimate with the two free-end bounds for use at a prescribed witness. -/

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

omit [Fintype V] in
theorem side_single (ht : VertexTransitive X) (e : V) (S : Finset V) (g : Aut X)
    (x : List (Letters X p)) (hd : 1 ≤ D) :
    sideTest ht e p D (insideSet S) true 1 g x ≤ 3 := by
  have hm : 1 ≤ ((p.radius+3:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p.radius+3 by omega)
  have hh := rate_small hm hd
  rw [sideTest,Encounters.total,sum_range_one]
  refine (exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
  refine le_trans (mul_le_mul_of_nonneg_left ((readHits_cap ht e S true g x 1).trans ?_) hh.1) hh.2.1
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hd)

theorem LinearVisits.single (hv : LinearVisits W U₀ z₁ B)
    (hw : Light W) (hs : ∀ x y, best W x y = best W y x)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hb : 0 ≤ B) (hk : 2 ≤ K)
    (ht : VertexTransitive X) (e : V) (g : Aut X) (hx : x.length = 1) :
    wordExp ht e p (softHits W ω U₀ z₁) (overlapRate p.radius K ω B) g x ≤ 3 := by
  refine (hv.word_mix hw hs hω hω' hb hk ht e true g hx).trans ?_
  have hd (b : ℕ) : 1 ≤ waitLength K b := by have := wait_large K b; omega
  refine (add_le_add le_rfl (sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (side_single ht e _ g x (hd b)) (mixWeight_nn b))).trans ?_
  rw [← Finset.sum_mul]
  linarith [mixWeight_sum (shellLimit W)]

structure WitnessControl (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (R : ℕ) (f : V → ℝ) (t : ℝ) : Prop where
  single : ∀ g (x : List (Letters X p)), x.length = 1 → wordExp ht e p f t g x ≤ 3
  sides : ∀ N, N < R → ∀ dir v, freePay ht e p w dir N v (wordExp ht e p f t) ≤ 12

theorem Selected.witness_control (s : Selected ht e p α ε H C u L b₀ w R)
    (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hb : 0 ≤ B)
    (hk : SufficientWait p.radius (freeRate α) B K) (hl : shortEnd u+2 ≤ K) :
    WitnessControl ht e p w R (softHits (walkMetric ht e p w) ω U₀ z₁) (overlapRate p.radius K ω B) :=
  ⟨fun g _ hx => hv.single (walk_light _ _ _ _) (walk_symm _ _ _ _) hω hω' hb hk.1 ht e g hx,
    fun _ hn dir v => s.free_overlap hn dir v hv hω hω' hb hk hl⟩

theorem WitnessControl.forward (h : WitnessControl ht e p w R f t) (hj : j < R) (g : Aut X) :
    (model ht e p w).keptAvg j (wordExp ht e p f t g) ≤ 12 := by
  have hh := (aligned_cost w (unit_charge ht e p) (wordExp_covariant ht e p f t) j g).trans_le
    (h.sides j hj true (g • e))
  simpa only [forwardPay,one_mul] using hh

end LinearCycles.Pieces
end
