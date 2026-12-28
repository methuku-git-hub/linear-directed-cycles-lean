module

public import LinearCycles.SpliceMean

/-! Averaging the density bound uses the original submasses of the intervening walk. A deterministic envelope for their sum is sufficient. -/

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
variable (s : Selected ht e p α ε H C u L b w R)
    (J : p.sizes) (hp : 0 < J.val) (ht' : 10^24 ≤ (t:ℝ))
    (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (hk : (powers t).anchor R ≤ k) (hk' : k ≤ R) (hg : g • e = e)
include s hp ht' hs hl hk hk' hg

theorem Selected.splice_mean (m : ℕ) :
    let a := powers t
    let P := (model ht e p w).terminalLaw R
    let Y := scores (level ht e p R a w) a.incline
    (joint P Y a.left a.depth).mean
      (fun z => spliceRisk ht e p w J R t k m g z.1.val z.2) ≤ (joinCost p J)^2 * (2/(t:ℝ)^10) := by
  let a := powers t
  let P := (model ht e p w).terminalLaw R
  let Y := scores (level ht e p R a w) a.incline
  have hh := mul_le_mul_of_nonneg_left (s.rotated_risk ht' hs hl hk hk' hg)
    (sq_nonneg (joinCost p J))
  rw [← Law.scale] at hh
  refine le_trans (Law.mono_support _ ?_) hh
  intro z hz
  have hu : a.left+1 < k := by
    have hf := Window.fits_short hs
    unfold Window.fits at hf
    unfold Window.anchor at hk
    unfold a
    omega
  have hi := z.1.isLt
  exact s.splice_point J hp (by unfold a at hu; omega) hk' hg
    (joint_support P Y hz)

theorem Selected.splice_sum {U : Finset ℕ} {r : ℕ → ℝ} (hr : ∀ m ∈ U, 0 ≤ r m)
    (hu : (∑ m ∈ U, r m)*(joinCost p J)^2 ≤ (t:ℝ)) :
    let a := powers t
    let P := (model ht e p w).terminalLaw R
    let Y := scores (level ht e p R a w) a.incline
    (joint P Y a.left a.depth).mean (fun z =>
      ∑ m ∈ U, r m * spliceRisk ht e p w J R t k m g z.1.val z.2) ≤ 2/(t:ℝ)^9 := by
  have hh := sum_le_sum (s := U) fun m hm => mul_le_mul_of_nonneg_left
    (s.splice_mean J hp ht' hs hl hk hk' hg m) (hr m hm)
  dsimp only
  rw [Law.sum]
  simp_rw [Law.scale]
  refine hh.trans ?_
  rw [← Finset.sum_mul,← mul_assoc]
  have hx : 0 < (t:ℝ) := by linarith
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2/(t:ℝ)^10)).trans_eq
    (by field_simp)

end LinearCycles.Pieces
end
