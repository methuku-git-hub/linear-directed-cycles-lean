module

public import LinearCycles.RotatedTransfer

/-! Normalized risk of the failed predecessor test when joining a walk with an independently chosen frame. -/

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
variable {g : Aut X}
variable (s : Selected ht e p α ε H C u L b w R) (ht' : 10^24 ≤ (t:ℝ))
    (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
include s ht' hs hl

theorem Selected.rotated_risk (hk : (powers t).anchor R ≤ k) (hk' : k ≤ R) (hg : g • e = e) :
    let a := powers t
    let P := (model ht e p w).terminalLaw R
    let Y := scores (level ht e p R a w) a.incline
    (joint P Y a.left a.depth).mean (fun z =>
      rotatedRisk ht e p R a w (t^25) (t^50) ((t:ℝ)^6) k g z.1.val z.2) ≤ 2/(t:ℝ)^10 := by
  let a := powers t
  have hp : 0 < (t:ℝ) := by linarith
  have hn : 0 < t := by exact_mod_cast hp
  have he := s.rotate_transfer (Window.fits_short hs) hk hk' (by positivity : 0 < t^25)
    (by positivity : 0 < t^50) ((t:ℝ)^6) hg
  have hv := prior_small ht' hs hl
  have hm := (log_controls s.pos ht' hl).1
  have hf : 4*(t:ℝ) ≤ (t:ℝ)^77 := by
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right ht' hp.le] : 4*(t:ℝ) ≤ (t:ℝ)^2)
      (pow_le_pow_right₀ (by linarith) (by decide))
  have hz := s.cut_mass ht' hs hl
  apply le_of_mul_le_mul_left _ (show 0 < normalizer ht e p R a w from Z_pos _ _ _ _)
  refine he.trans (le_trans (b := 2*(t:ℝ)^77) ?_ ?_)
  · linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  unfold a
  rw [show (77:ℕ)+10=87 by decide,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right hz (by norm_num)

end LinearCycles.Pieces
end
