module

public import LinearCycles.WholeBlock
public import LinearCycles.CrossGeometry

/-! Stationary pair count at a single gap, summed over its possible starting positions. The exponential rate is independent of the length and the radius. -/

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

def spreadRate (α : ℝ) (C : ℕ) := crossAlpha (freeRate α) C 1

def spreadFactor (u r C : ℕ) := localFactor C 1 * pairScale u r

theorem spreadRate_pos (ha : 0 < α) (C : ℕ) : 0 < spreadRate α C :=
  cross_pos _ _ (freeRate_pos ha)

theorem spreadFactor_nn (u r C : ℕ) : 0 ≤ spreadFactor u r C := by
  unfold spreadFactor localFactor pairScale
  positivity

theorem pair_power (ha : 0 < α) (ht' : 0 ≤ t) (p : Plan) (u C : ℕ) :
    let d := pairScale u p.radius * exp (-(spreadRate α C * t))
    let h := pairScale u p.radius * exp (-(freeRate α * t))
    h ≤ d ∧ h ≤ d^(localDegree C 1) := by
  have hh : 1 ≤ localDegree C 1 := by unfold localDegree; omega
  have hp : 0 < (localDegree C 1:ℝ) := by exact_mod_cast hh
  have hs := pairScale_one u p
  dsimp only
  constructor
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (cross_le C 1 (freeRate_pos ha).le) ht'))) (zero_le_one.trans hs)
  rw [mul_pow,← exp_nat_mul,show (localDegree C 1:ℝ)*(-(spreadRate α C*t)) =
    -(freeRate α*t) by unfold spreadRate crossAlpha; field_simp]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by omega)) (exp_pos _).le

theorem Selected.spread_gap (s : Selected ht e p α ε H C u L b₀ w R)
    (hc : c.fits R) (hl : 0 < l) (hl' : l < R) (a : Pair p.radius)
    (ht' : 0 ≤ t) (hd : best (walkMetric ht e p w) v v' ≤ exp (-t)) :
    (cutLaw ht e p R c w).mean (fun z => ∑ i ∈ Icc 1 (R-l),
      visit (p := p) (slotOrbit ht e p a v v') l z.2 i) ≤
      (R:ℝ) * spreadFactor u p.radius C * exp (-(spreadRate α C * t)) *
        (((l:ℝ)+1) * decay (spreadRate α C) l) := by
  have ha := s.plan.wide.alpha
  have hh := s.pair_decay hl hl' a ht' hd
  obtain ⟨h₁,h₂⟩ := pair_power ha (by positivity : 0 ≤ (l:ℝ)+t) p u C
  have hp : 0 ≤ pairScale u p.radius := zero_le_one.trans (pairScale_one _ _)
  refine (s.whole_count hc hl (slotOrbit_unit _ _ _ _ _ _)
    (by positivity : 0 ≤ pairScale u p.radius * exp (-(spreadRate α C * ((l:ℝ)+t))))
    hl' (hh.trans h₁) (hh.trans h₂)).trans ?_
  rw [mul_add (spreadRate _ _),neg_add,exp_add]
  have he : exp (-(spreadRate α C * (l:ℝ))) ≤ decay (spreadRate α C) l := by
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (curved_le hl) (spreadRate_pos ha C).le))
  have hf := spreadFactor_nn u p.radius C
  refine le_trans (b := (R:ℝ)*spreadFactor u p.radius C*exp (-(spreadRate α C*t)) *
    (((l:ℝ)+1)*exp (-(spreadRate α C * (l:ℝ))))) (le_of_eq (by unfold spreadFactor; ring)) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

end LinearCycles.Pieces
end
