module

public import LinearCycles.AlarmBounds
public import LinearCycles.FourFamilies

/-! The large-rectangle tests are single-center events with integer size equal to the floor of the target degree. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (a : Slack K Q k)
variable (C : Rules ↥L (fun _ : ↥L => Bool))
  (hread : C.reads id) (hcost : ∀ i, C.expected (bids L hr) i ≤ r⁻¹/10^6)
open Region
variable {Z : Type} [Fintype Z] {J : Z → Finset E} {t : Z → ℝ} {R ℓ : ℝ}
  {u : ℕ} {X : Digraph V}
  (hc : CountData (adjacent src dst) J t d R ℓ)
variable [Fintype V]
variable (hv : ∀ v, ((around X (100*(2*u)) v).card:ℝ) ≤ exp (2*ℓ))
  (hf : ∀ z, (fiber src dst true z).card ≤ d)
  (hs : ∀ x, ReachWithin (undirected X) (6*u) (src x) (dst x))
  (hd : RangeBound X u dst C)

abbrev rectangles (src dst : E → V) (L : Finset (Cell E)) (K D : ℝ) (b : Bool) :=
  (atPoints (tooFew src dst L K D b)).stretch ⌊D⌋₊

include g he a hv hc in
theorem rectangle_bounds (hl : 12*ℓ ≤ D) (b : Bool) :
    (rectangles src dst L K D b).Bounds (bids L hr) X (2*u) (station dst) (9+3*R) Q := by
  have hh := hc.scale
  have hD : 1 ≤ D := by linarith
  have h₁ : 0 < ⌊D⌋₊ := Nat.floor_pos.mpr hD
  have h₂ := Nat.floor_le (by linarith : 0 ≤ D)
  have h₃ := Nat.lt_floor_add_one D
  have hp := point_bounds (bids L hr) (tooFew src dst L K D b) (o := station dst)
    (by linarith : 0 ≤ 2*ℓ) hv (fun _ _ _ _ _ hy => fewer_local g.valid hy)
    (fun v => g.too_few hr he a hD b v)
  refine Family.stretch_bounds _ _ hp h₁ ?_ ?_
  · linarith only [h₃,hh,hl,mul_nonneg hc.rate (Nat.cast_nonneg (α := ℝ) ⌊D⌋₊)]
  have hn : 0 ≤ Q := by linarith [a.charge]
  linarith only [mul_le_mul_of_nonneg_left h₂ hn,mul_nonneg hn (by linarith : 0 ≤ D)]

end LinearCycles.Cascade
end
