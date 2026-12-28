module

public import LinearCycles.WalkPrediction
public import LinearCycles.PriorRates

/-! For the concrete cut law the normalized expected mass of failing pasts is at most the inverse tenth power of the base. -/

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

def pastRisk (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window) (w : Edge X → ℝ)
    (t k : ℕ) (i : ℕ) (z : Word X p R) :=
  (model ht e p w).prediction (i+1) (missing (tiltedWord ht e p R a w)
    (t^25) (t^50) ((t:ℝ)^6) i) (part (List.ofFn z) (i+1) k)

variable (s : Selected ht e p α ε H C u L b w R) (ht' : 10^24 ≤ (t:ℝ))
    (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
include s ht' hs hl

theorem Selected.cut_mass : (t:ℝ)^87 ≤ normalizer ht e p R (powers t) w := by
  let Z' := normalizer ht e p R (powers t) w
  have hZ : 0 ≤ Z' := (Z_pos _ _ _ _).le
  have hp : 0 < (t:ℝ) := by linarith
  have he := (power_net ht' hl).trans (s.normalizer_lb (Window.fits_short hs))
  have hh := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_jump ht' hl) (by norm_num : (0:ℝ) ≤ 2)) hZ)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(t:ℝ) by positivity)
  have hx := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ (t:ℝ))
    (by positivity : 0 ≤ (t:ℝ)^88)
  exact le_trans (by linarith only [hx]) hh

theorem Selected.past_risk (hk : (powers t).anchor R ≤ k) (hk' : k ≤ R) :
    let a := powers t
    let P := (model ht e p w).terminalLaw R
    let Y := scores (level ht e p R a w) a.incline
    (joint P Y a.left a.depth).mean
      (fun z => pastRisk ht e p R a w t k z.1.val z.2) ≤ 1/(t:ℝ)^10 := by
  let a := powers t
  let P := (model ht e p w).terminalLaw R
  let Y := scores (level ht e p R a w) a.incline
  have hp : 0 < (t:ℝ) := by linarith
  have hn : 0 < t := by exact_mod_cast hp
  have hh := (s.transfer (Window.fits_short hs) hk hk' (by positivity : 0 < t^25)
    (by positivity : 0 < t^50) ((t:ℝ)^6)).trans (prior_small ht' hs hl)
  apply le_of_mul_le_mul_left _ (Z_pos P Y a.left a.depth)
  rw [joint_mean P Y _ _ (pastRisk ht e p R a w t k)]
  refine hh.trans ?_
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rw [← pow_add]
  exact s.cut_mass ht' hs hl

end LinearCycles.Pieces
end
