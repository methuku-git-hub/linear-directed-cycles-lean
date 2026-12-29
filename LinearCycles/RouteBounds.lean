module

public import LinearCycles.RouteDistance

/-! Transfer volume, linear visits and the pair bound to the finite distance. The error in each pair affinity is at most the inverse fourth power of the scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real ListChoice
variable {W : Kernel V} {x y z : V} {N : ℕ} {ω t : ℝ}
variable (hw : Light W) (ho : 0 < ω) (hs : ∀ x y, best W x y = best W y x)
    {A M : ℝ} {U : Finset V}
include hw ho hs

theorem route_volume (hv : ∀ x t, ((near W x t).card:ℝ) ≤ 2 * exp t)
    (ha : 2 ≤ A) (ha' : 1/ω + 1 ≤ A) (N : ℕ) (x : V) (ht : 1 ≤ t) :
    ((univ.filter fun y => (routeGauge W N ω hw hs ho).dist x y ≤ t).card:ℝ) ≤ exp (A*t) := by
  by_cases he : t < farRadius V N
  · refine le_trans (b := ((near W x (t / ω)).card:ℝ)) (Nat.cast_le.mpr (card_le_card ?_))
      ((hv _ _).trans ?_)
    · exact fun y hy => mem_filter.mpr ⟨mem_univ _,short_route hw ho hs (mem_filter.mp hy).2 he⟩
    have h₂ : 2 ≤ exp t := by linarith only [ht,add_one_le_exp t]
    refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    have hu := mul_le_mul_of_nonneg_right ha' (zero_le_one.trans ht)
    rw [add_mul,one_div,inv_mul_eq_div,one_mul] at hu
    rwa [add_comm]
  have hh : (Fintype.card V:ℝ) ≤ t := by
    have hu := le_of_not_gt he
    unfold farRadius at hu
    linarith only [hu,show 0 ≤ (N:ℝ)^4 by positivity]
  refine le_trans (Nat.cast_le.mpr (card_le_univ _)) (hh.trans ?_)
  exact (le_mul_of_one_le_left (zero_le_one.trans ht) (by linarith only [ha])).trans
    (by linarith only [add_one_le_exp (A*t)])

theorem route_growth (hv : LinearVisits W U id M) (ha : 2 ≤ A) (hm : M ≤ A*ω)
    (ho' : ω ≤ 1) (N : ℕ) (x : V) (ht : 1 ≤ t) :
    ((U.filter fun y => (routeGauge W N ω hw hs ho).dist x y ≤ t).card:ℝ) ≤ A*t := by
  by_cases he : t < farRadius V N
  · have hh : 1 ≤ t/ω := (one_le_div ho).mpr (ho'.trans ht)
    refine le_trans (b := ((U.filter fun y => id y ∈ near W x (t/ω)).card:ℝ))
      (Nat.cast_le.mpr (card_le_card ?_)) ((hv _ _ hh).trans ?_)
    · exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,mem_filter.mpr
        ⟨mem_univ _,short_route hw ho hs (mem_filter.mp hy).2 he⟩⟩
    exact (mul_le_mul_of_nonneg_right hm (zero_le_one.trans hh)).trans_eq (by
      rw [mul_assoc,mul_div_cancel₀ _ ho.ne'])
  have hh : (Fintype.card V:ℝ) ≤ t := by
    have hu := le_of_not_gt he
    unfold farRadius at hu
    linarith only [hu,show 0 ≤ (N:ℝ)^4 by positivity]
  exact (Nat.cast_le.mpr (card_le_univ _)).trans
    (hh.trans (le_mul_of_one_le_left (zero_le_one.trans ht) (by linarith only [ha])))

theorem route_affinity (hn : 0 < (N:ℝ)) (x y : V) :
    psi ((routeGauge W N ω hw hs ho).dist x y) ≤ affinity W ω x y + Lists.trialRate N 4 := by
  have ht : 0 ≤ Lists.trialRate N 4 := by unfold Lists.trialRate; positivity
  rcases le_total (routeFloor V N ω) (best W x y) with h|h
  · have hu : 0 < best W x y := (exp_pos _).trans_le h
    simp only [routeGauge,strength,max_eq_right h,affinity,hu,↓reduceIte,le_add_iff_nonneg_right,ht]
  have he : (routeGauge W N ω hw hs ho).dist x y = farRadius V N := by
    dsimp only [routeGauge,strength]
    rw [max_eq_left h,routeFloor,log_exp,neg_neg,mul_div_cancel₀ _ ho.ne']
  rw [he]
  refine le_add_of_nonneg_of_le (by unfold affinity; split <;> [exact (exp_pos _).le;exact le_rfl]) ?_
  rw [Lists.trialRate,le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right (show (N:ℝ)^4 ≤ farRadius V N by
    unfold farRadius; linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
    (exp_pos _).le).trans (Scheme.psi_small (far_two V N))

theorem route_decay {b : ℝ} (hb : 200*ω ≤ b) (N : ℕ) (x y : V) :
    exp (-(b*((routeGauge W N ω hw hs ho).dist x y/ω))) ≤
      exp (-(200*(routeGauge W N ω hw hs ho).dist x y)) := by
  rw [exp_le_exp,neg_le_neg_iff]
  have ht := (routeGauge W N ω hw hs ho).nn x y
  exact le_trans (le_of_eq (by rw [mul_assoc,mul_div_cancel₀ _ ho.ne']))
    (mul_le_mul_of_nonneg_right hb (div_nonneg ht ho.le))

end LinearCycles.Pieces
end
