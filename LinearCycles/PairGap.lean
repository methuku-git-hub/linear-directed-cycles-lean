module

public import LinearCycles.SlotOrbit
public import LinearCycles.FreeRate

/-! The pair test under the isolated law decays exponentially in the intervening gap. Keep the initial piece fixed when applying the last-slot estimate, then average its translated initial slot. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.pair_suffix (hl : shortEnd u < k) (hk : k+1 < R) (a : Pair p.radius)
    (v z : V) (hx : x.length = 1) :
    (model ht e p w).keptAvg (k+1) (fun y => slotOrbit ht e p a v z (x++y)) ≤
      2*exp (-(α*k)/100) := by
  let D := model ht e p w
  let b := initial e p.radius a.1.val x
  let T := fun g : Aut X => atVertex v (g • b)
  let G := fun g y => T g * finishHit ht e p a.2 (g * frame ht e x) z y
  have he : (Fintype.card V:ℝ) * (flat (Aut X)).mean T = 1 :=
    (flat_sum ht b (atVertex v)).trans (atVertex_sum v)
  have hh (g : Aut X) : D.keptAvg (k+1) (G g) ≤ T g * (2*exp (-(α*k)/100)) := by
    unfold G
    rw [D.kept_scale]
    exact mul_le_mul_of_nonneg_left (s.free_finish hl hk _ _ _) (atVertex_unit _ _).1
  have hu := mul_le_mul_of_nonneg_left ((flat (Aut X)).mono hh)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  rw [Law.scale_right,← mul_assoc,he,one_mul,← kept_average ht e w (k+1) G,← D.kept_scale] at hu
  refine le_trans (le_of_eq (D.kept_congr ?_)) hu
  intro y hy
  simp only [slotOrbit,orbit_product,initial_append _ _ _ (by omega : 0 < x.length),
    final_append _ _ _ _ _ (by omega : 0 < y.length),G,T,b,finishHit,mul_smul]

theorem Selected.pair_gap (hl : shortEnd u < k) (hk : k+2 < R)
    (a : Pair p.radius) (v z : V) :
    (model ht e p w).keptAvg (k+2) (slotOrbit ht e p a v z) ≤
      4*exp (-(α*k)/100) := by
  let D := model ht e p w
  rw [show k+2 = 1+(k+1) by omega]
  refine (D.kept_split s.advance.1 s.plan.bounds.small (by omega : 1+(k+1) < R)
    (F := slotOrbit ht e p a v z) (fun _ => (slotOrbit_unit _ _ _ _ _ _ _).1)).trans ?_
  rw [show 4*exp (-(α*k)/100) = 2*(2*exp (-(α*k)/100)) by ring]
  exact mul_le_mul_of_nonneg_left (D.kept_le (s.advance.1 _ (by omega)).1 fun _ hx =>
    s.pair_suffix hl (by omega) a v z hx) (by norm_num)

theorem Selected.pair_raw (hk : k+1 < R) (a : Pair p.radius) (v z : V) :
    (model ht e p w).keptAvg (k+1) (slotOrbit ht e p a v z) ≤
      exp ((k+1:ℕ):ℝ) * (metricFactor p (k+1) * best (walkMetric ht e p w) v z) :=
  (s.free_raw hk (F := slotOrbit ht e p a v z) (fun _ => (slotOrbit_unit _ _ _ _ _ _ _).1)).trans
    (mul_le_mul_of_nonneg_left (slotOrbit_raw ht e p w a v z (s.horizon_gt (by omega))) (exp_pos _).le)

end LinearCycles.Pieces
end
