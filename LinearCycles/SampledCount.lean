module

public import LinearCycles.LocalLabels
public import LinearCycles.SampledBoard

/-! The tested lists and the sampled arc graph meet every hypothesis of the rooted witness count. -/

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

include s net hτ hB hp hc hv hd a ht in
theorem count_data :
    CountData (adjacent start finish) (testsOn R X r F D (height N) B Z W)
      (limits X r F D (height N) B p Z W) (rootDegree N) (rootRate N) (height N) := by
  have he := a.volume.trans_eq hd.symm
  constructor
  · linarith only [a.big]
  · linarith only [a.rate]
  · exact a.span
  · exact adj_degree (degree_nat s hd (mul_pos hp hB))
  · intro l
    exact list_upper net hp l ht
  · intro l
    have hl := limit_height net hτ hB a.big hp he l
    have hh : (1:ℝ) ≤ (places l).card := by exact_mod_cast places_pos l
    exact (le_mul_of_one_le_right (by linarith only [a.big]) hh).trans hl
  intro x n
  rw [filter_congr_decidable]
  exact label_count net hτ hB a.big hp hc hv he x n

end LinearCycles.Tests
end
