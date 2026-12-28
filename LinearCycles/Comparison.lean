module

public import LinearCycles.Correction
public import LinearCycles.CommonFuture

/-! Normalization, rejection and interpolation in the comparison update. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open scoped Classical
open Finset

namespace Law
variable {Ω : Type} [Fintype Ω] (p : Law Ω)

def center (f : Ω → ℝ) (y : Ω) : ℝ := f y - p.mean f

theorem center_mean (f : Ω → ℝ) : p.mean (p.center f) = 0 := by
  unfold center
  rw [minus,mean_const,sub_self]

theorem center_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) (y : Ω) :
    p.center (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, p.center (f i) y := by
  simp only [center,Law.sum,sum_sub_distrib]

theorem center_scale (w : ℝ) (f : Ω → ℝ) (y : Ω) :
    p.center (fun z => w*f z) y = w * p.center f y := by
  rw [center,center,scale,mul_sub]

theorem center_add (f g : Ω → ℝ) (y : Ω) :
    p.center (fun z => f z + g z) y = p.center f y + p.center g y := by
  rw [center,center,center,plus]; ring

theorem center_sub_one (f : Ω → ℝ) (y : Ω) :
    p.center (fun z => f z - 1) y = p.center f y := by
  rw [center,center,minus,mean_const]; ring

end Law

namespace Comparison
variable {Ω : Type} [Fintype Ω] (p : Law Ω)

def masked (A : Ω → Prop) (G : Ω → ℝ) (y : Ω) := if A y then 0 else G y

def provisional (π' : ℝ) (A : Ω → Prop) (G : Ω → ℝ) (y : Ω) :=
  masked A G y / ((1-π') * p.mean G)

/-- The original denominator is retained when masking active families.
The activation loss is a lower bound on mean normalized mass on activation,
with no independence between activation and the numerator. -/
theorem masked_mean {π π' η : ℝ} {A : Ω → Prop} {G : Ω → ℝ}
    (hg : 0 < p.mean G) (ha : p.prob A = π)
    (h : p.mean (fun y => if A y then max 0 (1-G y/p.mean G) else 0) ≤ π*η)
    (h₁ : 0 ≤ π') (h₂ : π' < 1) (h₃ : 0 ≤ π-π') (h₄ : 2*π*η ≤ π-π') :
    p.mean (provisional p π' A G) ≤ 1 - (π-π')/2 := by
  have hd := sub_pos.mpr h₂
  have he : p.mean (fun y => G y / p.mean G) = 1 := by
    simp only [div_eq_mul_inv,Law.scale_right,mul_inv_cancel₀ hg.ne']
  have hi (y : Ω) : (1-π') * provisional p π' A G y ≤ G y / p.mean G -
      (if A y then 1 else 0) + (if A y then max 0 (1-G y/p.mean G) else 0) := by
    by_cases hy : A y
    · simp only [provisional,masked,ite_eq_left hy,zero_div,mul_zero]
      linarith [le_max_right (0:ℝ) (1-G y/p.mean G)]
    simp only [provisional,masked,ite_eq_right hy,sub_zero,add_zero]
    exact le_of_eq (by field_simp)
  have hm := p.mono hi
  rw [Law.scale,Law.plus,Law.minus,he,show p.mean (fun y => if A y then 1 else 0) = π from ha] at hm
  apply le_of_mul_le_mul_left _ hd
  nlinarith [mul_nonneg h₁ h₃]

variable {ν ι κ : Type} [Fintype ν] [Fintype ι] [Fintype κ]

def residual (g : Ω → ℝ) (single : ι → Ω → ℝ) (y : Ω) :=
  p.center g y - ∑ i, p.center (single i) y

/-- The single-coordinate term is centered separately in each coordinate.
No independence assumption is used in this identity. -/
theorem split_center (w : ν → ℝ) (single : ν → ι → Ω → ℝ)
    (U : κ → ι → Ω → ℝ) (V : ι → Ω → ℝ)
    (he : ∀ i y, ∑ v, w v * (single v i y - 1) = (∑ k, U k i y) + V i y)
    (y : Ω) :
    (∑ v, w v * ∑ i, p.center (single v i) y) =
      (∑ k, ∑ i, p.center (U k i) y) + ∑ i, p.center (V i) y := by
  simp only [Finset.mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset κ)),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e := congrArg (fun f => p.center f y) (funext (he i))
  simp only [Law.center_sum,Law.center_add,Law.center_scale,Law.center_sub_one] at e
  exact e


theorem provisional_center (π' : ℝ) (A : Ω → Prop) (G : Ω → ℝ) (y : Ω) :
    p.center (provisional p π' A G) y =
      (masked A G y - p.mean (masked A G)) / ((1-π') * p.mean G) := by
  unfold Law.center provisional
  simp only [div_eq_mul_inv,Law.scale_right,sub_mul]

def change (U : κ → ι → Ω → ℝ) (y : Ω) := ∑ k, ∑ i, p.center (U k i) y
def noise (V : ι → Ω → ℝ) (y : Ω) := ∑ i, p.center (V i) y
def allowance (ε : ℝ) (w : ν → ℝ) (g : ν → Ω → ℝ) (single : ν → ι → Ω → ℝ)
    (χ : ν → Ω → ℝ) (y : Ω) :=
  4*ε + ∑ v, w v * (|residual p (g v) (single v) y| + 4 * χ v y)

theorem provisional_bound {w : ν → ℝ} (hw : ∀ v, 0 ≤ w v) {d : ℝ}
    (g : ν → Ω → ℝ) (single : ν → ι → Ω → ℝ)
    (U : κ → ι → Ω → ℝ) (V : ι → Ω → ℝ)
    (he : ∀ i y, ∑ v, w v * (single v i y - 1) = (∑ k, U k i y) + V i y)
    (hg : ∀ v, p.mean (g v) ≤ 1 - d/2) (y : Ω) :
    (∑ v, w v * (g v y - 1)) ≤ -(d/2)*(∑ v, w v) + change p U y + noise p V y +
      ∑ v, w v * |residual p (g v) (single v) y| := by
  have h (v : ν) : w v * (g v y - 1) ≤ -(d/2)*w v +
      w v * ∑ i, p.center (single v i) y + w v * |residual p (g v) (single v) y| := by
    have hh := le_abs_self (residual p (g v) (single v) y)
    rw [residual,Law.center] at hh ⊢
    rw [mul_comm (-(d/2)),← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hg v]) (hw v)
  have ha := sum_le_sum (s := univ) (fun v _ => h v)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,split_center p w single U V he y] at ha
  unfold noise change
  rwa [add_assoc (-(d/2) * ∑ v, w v)]

/-- The negative drift absorbs the rejections. Changes from interpolation
are charged separately, so the error is defined before the allocation. -/
theorem round_bound {w : ν → ℝ} (hw : ∀ v, 0 ≤ w v) {d ε R Y : ℝ} (hd : 0 ≤ d)
    (g : ν → Ω → ℝ) (single : ν → ι → Ω → ℝ)
    (U : κ → ι → Ω → ℝ) (V : ι → Ω → ℝ)
    (he : ∀ i y, ∑ v, w v * (single v i y - 1) = (∑ k, U k i y) + V i y)
    (hg : ∀ v, p.mean (g v) ≤ 1 - d/2)
    (χ : ν → Ω → ℝ) (y : Ω)
    (hR : R ≤ d/10*(∑ v, w v) + ε)
    (hy : Y ≤ (∑ v, w v * g v y) + 4*R + ∑ v, w v * (4 * χ v y)) :
    Y - ∑ v, w v ≤ change p U y + noise p V y + allowance p ε w g single χ y := by
  have h := provisional_bound p hw g single U V he hg y
  simp only [mul_sub,mul_one,sum_sub_distrib] at h
  have h₀ := mul_nonneg hd (sum_nonneg (s := univ) (fun v _ => hw v))
  unfold allowance
  simp only [mul_add,sum_add_distrib]
  linarith

theorem keep_invariant {S Y Y₀ Z Δ X E Y' : ℝ}
    (hold : Y ≤ Y₀ + S + Z) (hy : Y' - Y ≤ Δ + X + E)
    (hkeep : clip (S+X+E) < 1) :
    Y' ≤ Y₀ + clip (S+X+E) + (Z+Δ) ∧ Y' ≤ Y₀ + 1 + (Z+Δ) := by
  have h : S+X+E ≤ clip (S+X+E) := by
    unfold clip at *
    rcases le_total 1 (max 0 (S+X+E)) with h | h
    · rw [min_eq_left h] at hkeep; exact (lt_irrefl _ hkeep).elim
    rw [min_eq_right h]
    exact le_max_right _ _
  constructor <;> linarith
end Comparison
end LinearCycles
end
