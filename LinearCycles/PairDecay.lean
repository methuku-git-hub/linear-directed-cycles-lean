module

public import LinearCycles.PairGap
public import LinearCycles.LocalRate

/-! Exponential decay in both the full interval length and the distance. The scale factor absorbs all the short intervals, including pairs of slots in a single piece. -/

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

def pairScale (u r : ℕ) := 8*((r+3:ℕ):ℝ)^2 * exp ((shortEnd u:ℝ)+2)

theorem pairScale_ge (u : ℕ) (p : Plan) : hitFactor p ≤ pairScale u p.radius :=
  le_mul_of_one_le_right ((show 0 ≤ (8:ℝ) by norm_num).trans (factor_large p)) (one_le_exp (by positivity))

theorem pairScale_one (u : ℕ) (p : Plan) : 1 ≤ pairScale u p.radius :=
  (by norm_num : (1:ℝ) ≤ 8).trans ((factor_large p).trans (pairScale_ge u p))

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.pair_length (hm : m < R) (a : Pair p.radius) (v z : V) :
    (model ht e p w).keptAvg m (slotOrbit ht e p a v z) ≤
      pairScale u p.radius * exp (-(α*m)/100) := by
  have ha := s.plan.wide.upper
  change _ ≤ hitFactor p * exp ((shortEnd u:ℝ)+2) * _
  rw [mul_assoc,← exp_add]
  by_cases hh : m ≤ shortEnd u+2
  · refine le_trans ((model ht e p w).kept_bound s.advance.1 hm
      (fun _ => (slotOrbit_unit ht e p a v z _).2)) ?_
    refine one_le_mul_of_one_le_of_one_le (by linarith [factor_large p]) (one_le_exp ?_)
    have he : (m:ℝ) ≤ shortEnd u+2 := by exact_mod_cast hh
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) m) ha,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  refine (s.pair_gap (by omega) hm a v z).trans (mul_le_mul (by linarith [factor_large p])
    (exp_le_exp.mpr ?_) (exp_pos _).le (by linarith [factor_large p]))
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (shortEnd u)]

theorem Selected.pair_decay (hl : 0 < m) (hm : m < R) (a : Pair p.radius)
    (ht' : 0 ≤ t) (hd : best (walkMetric ht e p w) v v' ≤ exp (-t)) :
    (model ht e p w).keptAvg m (slotOrbit ht e p a v v') ≤
      pairScale u p.radius * exp (-(freeRate α * ((m:ℝ)+t))) := by
  have ha := s.plan.wide.alpha
  have hu := s.plan.wide.upper
  have hs := pairScale_ge u p
  have hp : 0 ≤ pairScale u p.radius := zero_le_one.trans (pairScale_one u p)
  rcases le_total t (10*(m:ℝ)) with hh|hh
  · refine (s.pair_length hm a v v').trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp)
    unfold freeRate
    linarith [mul_le_mul_of_nonneg_left hh ha.le,mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) m)]
  have hr : (model ht e p w).keptAvg m (slotOrbit ht e p a v v') ≤
      exp m * (metricFactor p m * best (walkMetric ht e p w) v v') := by
    obtain _|k := m
    · omega
    exact s.pair_raw hm a v v'
  have he : 0 ≤ metricFactor p m := by unfold metricFactor; positivity
  refine (hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd he) (exp_pos _).le)).trans ?_
  rw [show exp m * (metricFactor p m * exp (-t)) =
      (4*((p.radius+3:ℕ):ℝ)^2)*exp (4*m-t) by
    unfold metricFactor
    rw [show 4*(m:ℝ)-t = m + (3*(m:ℝ)) + -t by ring,exp_add,exp_add]
    ring]
  refine mul_le_mul (by unfold hitFactor at hs; linarith [sq_nonneg ((p.radius+3:ℕ):ℝ)])
    (exp_le_exp.mpr ?_) (exp_pos _).le hp
  unfold freeRate
  linarith [mul_le_of_le_one_left (by positivity : 0 ≤ (m:ℝ)+t) hu,Nat.cast_nonneg (α := ℝ) m]

end LinearCycles.Pieces
end
