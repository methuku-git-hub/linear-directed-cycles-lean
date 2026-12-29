module

public import LinearCycles.SampledCount
public import LinearCycles.MatchedTour

/-! The same local lemma can include additional events of rarity exp(−N²⁰) per unit, using the doubled base radius. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade Region Real Sampling
variable [Fintype V] {F r N k : ℕ} {X : Digraph V} {τ : ℝ} {D : Record.Decoder V}
  (net : Network X r τ B Z W) (hτ : τ ≤ 1/10^6) (hB : 0 < B) (hp : 0 < p)
  (hc : Counted X r B (height N) Z W F D)
  (hv : ∀ v, ((around X (100*r) v).card:ℝ) ≤ exp (height N))
  (hd : p*B = degreeScale N) (a : WitnessScale N k)
  (ht : ∀ b, Checked X r F (height N) B p Z W D (indicator (R b)))
open Law
variable {M : Finset (Cell (Active R))} {c : ℝ} (hr : 1 ≤ c)
  (hf : Law.Family V (fun _ : ↥M => Bool))

omit [Fintype V] in
include a in
theorem reserve_window
    (hb : hf.Bounds (bids M hr) X (2*r) (station finish) (6*height N) ((N:ℝ)^20)) :
    (hf.stretch (N^15)).Bounds (bids M hr) X (2*r) (station finish)
      (9+3*rootRate N) (20*rootRate N) := by
  have hn : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith [a.one])
  apply Family.stretch_bounds _ _ hb (by positivity) _ a.resize
  rw [Nat.cast_pow]
  unfold height
  have hh := mul_le_mul_of_nonneg_right a.rate (show 0 ≤ (N:ℝ)^15 by positivity)
  linarith only [hh,show 0 ≤ (N:ℝ)^15 by positivity]

include s net in
theorem active_short (x : Active R) :
    ReachWithin (undirected X) (6*r) (start x) (finish x) :=
  net.localArc.under _ _ ((mem_arcs _).mp (active_mem s x)).2

theorem double_volume (h : VertexTransitive X)
    (hv : ∀ v, ((around X (100*r) v).card:ℝ) ≤ exp (height N)) (v : V) :
    ((around X (100*(2*r)) v).card:ℝ) ≤ exp (2*height N) := by
  have ht := hv v
  rw [around,card_ball,← log_le_iff_le_exp
    (Nat.cast_pos.mpr (relationBall_card_bounds (undirected X) v _).1)] at ht ⊢
  rw [show 100*(2*r) = 100*r + 100*r by omega]
  exact (growth_subadd (underlying_vt h) v _ _).trans (by
    rw [two_mul]
    exact add_le_add ht ht)

end LinearCycles.Tests
end
