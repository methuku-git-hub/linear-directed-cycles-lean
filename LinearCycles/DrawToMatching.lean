module

public import LinearCycles.ReservationWindow
public import LinearCycles.ChooseCoins

/-! After any first sample with the cut and list guarantees, choose actual offer variables to retain the matching conclusion for every feasible allocation. -/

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
variable (hvt : VertexTransitive X)
  (g : Board start finish must M (degreeScale N))
  (C : Rules ↥M (fun _ : ↥M => Bool)) (hdist : RangeBound X r finish C)
  (hread : C.reads id) (hrank : C.rank k)
  (hcost : ∀ i, C.expected (bids M hr) i ≤ c⁻¹/10^6)
  (he : c⁻¹*degreeScale N = offerSize N)
  (hF : hf.Bounds (bids M hr) X (2*r) (station finish) (6*height N) ((N:ℝ)^20))

include s net hτ hB hp hc hv hd a ht hvt g hdist hread hrank hcost he hF in
theorem matched_draw (w : ExitWiring R)
    (hy : ∀ Y, smallRemoval X r F D (height N) B p Z W Y →
      Sampled Z W B p (fun b => R b \ Y)) :
    ∃ y, (independent (bids M hr)).mass y ≠ 0 ∧ hf.pass y ∧
      ∀ f, Feasible C.uses (fun i => C.fee i y) f →
        Nonempty (Matched R w (offers M y \ blocked C f) p (offerSize N)) := by
  have h₀ := count_data s net hτ hB hp hc hv hd a ht
  have h₁ := reserve_window a hr hf hF
  obtain ⟨y,hm,hpass,hl,hu⟩ := choose_coins hr g he a.slack C hread h₀
    (double_volume hvt hv) (degree_root s hd (mul_pos hp hB)) (active_short s net) hdist
    hcost hrank a.gap a.margin _ h₁
  refine ⟨y,hm,hpass,fun f h => ?_⟩
  refine matched_exists s net hτ hB a.big hp w hy (by rw [hd]; exact a.batch) a.slack.pos (offers_sub.trans g.valid) ?_ ?_
  · rw [hd]
    exact hl
  · rw [hd]
    exact hu f h

end LinearCycles.Tests
end
