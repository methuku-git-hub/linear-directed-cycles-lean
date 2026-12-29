module

public import LinearCycles.BalancedCompletion
public import LinearCycles.FirstCounts

/-! Simultaneous success of the offer tests yields a connected balanced sample, stable exit wiring and the required number of disjoint matchings. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade Region
variable [Fintype V] {F r : ℕ} {X : Digraph V} {L τ : ℝ} {D : Record.Decoder V}
  (net : Network X r τ B Z W) (hτ : τ ≤ 1/10^6)
  (hB : 0 < B) (hL : 10^18 ≤ L) (hp : 0 < p)
variable {O H : Finset (Cell (Active R))} {K : ℝ}
  (w : ExitWiring R)

structure Matched (R : Bool → Finset (Arc V)) (w : ExitWiring R)
    (P : Finset (Cell (Active R))) (p K : ℝ) where
  deleted : Finset (Active R)
  kept : Finset (Active R)
  completion : Completion deleted kept p
  stable : w.Stable kept
  valid : P ⊆ cells start finish
  choices : Pack kept P ⌊K/100⌋₊

include s net hτ hB hL hp in
theorem matched_exists
    (hr : ∀ Y, Sampling.smallRemoval X r F D L B p Z W Y →
      Sampled Z W B p (fun d => R d \ Y))
    (hd : 1 ≤ 2*tiny (p*B)) (hk : 0 < K) (ho : O ⊆ cells start finish)
    (hl : Large start finish O K (p*B))
    (ha : ∀ l U, Witness start finish (testsOn R X r F D L B Z W)
      (limits X r F D L B p Z W) (p*B) l U → ¬alarm must O H K U) :
    Nonempty (Matched R w (O \ H) p K) := by
  have hg := sample_degree s (mul_pos hp hB)
  have hc := list_cover s net hτ hB hL hp F D
  obtain ⟨S,hs,hu⟩ := clean_exists w hg hc hk hd ho ha
  have hy : Sampled Z W B p (afterLoss S) := hr (dropSet S) (under_removal hs)
  obtain ⟨T,ht⟩ := completion_exists S hy net hτ hB hp
  obtain ⟨f⟩ := many_matchings
    (hu.expands ht.retained ht.equal ho hd hk.le hl hg (clean_size hg hc hs)) ht.equal hk.le
  refine ⟨⟨S,T,ht,clean_stable w hu ht.retained.1 ht.retained.2,sdiff_subset.trans ho,?_⟩⟩
  convert f using 1
  ext
  simp only [mem_sdiff]

end LinearCycles.Tests
end
