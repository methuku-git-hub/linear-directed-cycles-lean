module

public import LinearCycles.CutSlide
public import LinearCycles.PredictionMass
public import LinearCycles.CutEnvelope
public import LinearCycles.BlockCount

/-! Over the first t shifts the total error is at most one before dividing the average by t. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}

theorem slide_price {Z E : ℝ} (ht : 10 ≤ (t:ℝ)) (hz : (t:ℝ)^87 ≤ Z)
    (he : (t:ℝ)^4*E ≤ 2*(t:ℝ)^4+2*t*Z) :
    (t:ℝ)^2*(3+E) ≤ Z := by
  have hp : 0 < (t:ℝ) := by linarith
  have hh := (pow_le_pow_right₀ (by linarith : 1 ≤ (t:ℝ)) (by decide : 4 ≤ 87)).trans hz
  have hu := mul_le_mul_of_nonneg_right (show 5+2*(t:ℝ) ≤ (t:ℝ)^2 by nlinarith)
    ((by positivity : 0 ≤ (t:ℝ)^4).trans hh)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ)^2)
  linarith only [hu,hh,he]

theorem Selected.slide (s : Selected ht e p α ε H C u L b w R)
    (ht' : 10^24 ≤ (t:ℝ)) (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (G : Word X p R → ℕ → ℝ) (hg : ∀ x i, 0 ≤ G x i ∧ G x i ≤ 1) :
    let Q := cutLaw ht e p R (powers t) w
    t * Q.mean (fun r => G r.2 r.1.val) ≤
      Q.mean (fun r => ∑ k ∈ Finset.range t, G r.2 (r.1.val+k)) + 1 := by
  have hp : 0 < t := by exact_mod_cast (by linarith : (0:ℝ) < t)
  have hv : t ≤ (powers t).left := Nat.le_self_pow (by decide) _
  refine slide_block _ _ (powers t).pos hg (by omega) hp
    (slide_price (by linarith) (s.cut_mass ht' hs hl) ?_)
  have hh := s.variation_bound (Window.fits_short hs)
  dsimp only at hh
  have hd := depth_eq (by linarith : 1 ≤ (t:ℝ))
  conv at hh => lhs; lhs; rw [hd]
  conv at hh => rhs; lhs; rhs; rw [hd]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_jump ht' hl) (by norm_num)) (Z_pos _ _ _ _).le))

end LinearCycles.Pieces
end
