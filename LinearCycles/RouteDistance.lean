module

public import LinearCycles.SelectionTheorem
public import LinearCycles.PackingAlternative

/-! A finite distance for the selection problem. A positive floor on route weights handles disconnected pairs and preserves the multiplicative triangle inequality. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real ListChoice
variable {W : Kernel V} {x y z : V} {N : ℕ} {ω t : ℝ}


def farRadius (V : Type) [Fintype V] (N : ℕ) := (N:ℝ)^4 + (Fintype.card V:ℝ) + 2

def routeFloor (V : Type) [Fintype V] (N : ℕ) (ω : ℝ) := exp (-(farRadius V N / ω))

def strength (W : Kernel V) (N : ℕ) (ω : ℝ) (x y : V) :=
  max (routeFloor V N ω) (best W x y)

theorem far_two (V : Type) [Fintype V] (N : ℕ) : 2 ≤ farRadius V N := by
  unfold farRadius
  exact le_add_of_nonneg_left (by positivity)

theorem strength_pos (W : Kernel V) (N : ℕ) (ω : ℝ) (x y : V) :
    0 < strength W N ω x y := (exp_pos _).trans_le (le_max_left _ _)

variable (hw : Light W) (ho : 0 < ω)
include ho

theorem floor_one (V : Type) [Fintype V] (N : ℕ) : routeFloor V N ω ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (zero_le_two.trans (far_two V N)) ho.le))

include hw
theorem strength_one (N : ℕ) (x y : V) : strength W N ω x y ≤ 1 :=
  max_le (floor_one ho _ _) (hw.one x y)

theorem strength_triangle (N : ℕ) (x y z : V) :
    strength W N ω x y * strength W N ω y z ≤ strength W N ω x z := by
  by_cases h₁ : routeFloor V N ω ≤ best W x y
  · by_cases h₂ : routeFloor V N ω ≤ best W y z
    · rw [strength,max_eq_right h₁,strength,max_eq_right h₂]
      exact (hw.triangle _ _ _).trans (le_max_right _ _)
    refine (mul_le_of_le_one_left (strength_pos _ _ _ _ _).le (strength_one hw ho N x y)).trans ?_
    exact max_le (le_max_left _ _) ((le_of_not_ge h₂).trans (le_max_left _ _))
  refine (mul_le_of_le_one_right (strength_pos _ _ _ _ _).le (strength_one hw ho N y z)).trans ?_
  exact max_le (le_max_left _ _) ((le_of_not_ge h₁).trans (le_max_left _ _))

def routeGauge (W : Kernel V) (N : ℕ) (ω : ℝ) (hw : Light W)
    (hs : ∀ x y, best W x y = best W y x) (ho : 0 < ω) : Gauge V where
  dist x y := ω * (-log (strength W N ω x y))
  nn x y := mul_nonneg ho.le (neg_nonneg.mpr
    (log_nonpos (strength_pos _ _ _ _ _).le (strength_one hw ho _ _ _)))
  self x := by simp [strength,hw.self,max_eq_right (floor_one ho V N)]
  symm x y := by rw [strength,strength,hs x y]
  triangle x y z := by
    rw [← mul_add,← neg_add]
    apply mul_le_mul_of_nonneg_left _ ho.le
    rw [← log_mul (strength_pos _ _ _ _ _).ne' (strength_pos _ _ _ _ _).ne',neg_le_neg_iff]
    exact log_le_log (mul_pos (strength_pos _ _ _ _ _) (strength_pos _ _ _ _ _))
      (strength_triangle hw ho N x y z)

variable (hs : ∀ x y, best W x y = best W y x)
include hs

theorem route_exp (N : ℕ) (x y : V) :
    exp (-((routeGauge W N ω hw hs ho).dist x y / ω)) = strength W N ω x y := by
  dsimp only [routeGauge]
  rw [mul_div_cancel_left₀ _ ho.ne',neg_neg,exp_log (strength_pos _ _ _ _ _)]

theorem route_bound (N : ℕ) (x y : V) :
    best W x y ≤ exp (-((routeGauge W N ω hw hs ho).dist x y / ω)) :=
  (le_max_right _ _).trans_eq (route_exp hw ho hs N x y).symm

theorem short_route (h : (routeGauge W N ω hw hs ho).dist x y ≤ t)
    (ht : t < farRadius V N) : exp (-(t / ω)) ≤ best W x y := by
  have he := (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right h ho.le))).trans_eq
    (route_exp hw ho hs _ _ _)
  exact (le_max_iff.mp he).resolve_left
    (not_le.mpr (exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right ht ho))))

theorem route_near (N : ℕ) (h : exp (-t) ≤ best W x y) :
    (routeGauge W N ω hw hs ho).dist x y ≤ ω*t := by
  have hh := neg_le_neg_iff.mp (exp_le_exp.mp (h.trans (route_bound hw ho hs N _ _)))
  exact (div_le_iff₀' ho).mp hh

end LinearCycles.Pieces
end
