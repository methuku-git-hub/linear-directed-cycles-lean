module

public import LinearCycles.PartLabel

/-! Simultaneous description of the two directed lists for every part
of a cut. Costs and decoding use the same fixed kernel parameters. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z S : Finset V}
open Region Real

theorem cover (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) (hd : 0 < D) (hS : S ⊆ Z)
    {r : ℕ} (hg : Span X r K) (e : V) (hr : ∀ v, 99/100 ≤ reverseMass K D R v)
    (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4)
    {L : ℝ} (hL : 16 ≤ L) (hD : 2*10^9*L ≤ D/20)
    (hvol : ((around X (3*r) e).card : ℝ) ≤ exp L) :
    let U := decoder K D B R Z T e
    let J := parts X r (cutPoints K T Z B e S)
    let W := arcWeight T Z e
    ∃ f : Finset V → Label V (around X (3*r) e).card,
      (∀ P ∈ J, Local X r (f P) ∧
        ((f P).atSet.card : ℝ) ≤ (16*Record.rate L (D/20)+1000/B) *
          portion (both X r U (10^9*L) Z (f P)) Z W ∧
        ∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → ∀ b : Prop,
          (side X r U (10^9*L) Z (f P) b i j ↔
            Near X (10*r) (f P).atSet i ∧ (i ∈ S ↔ b) ∧ (j ∈ S ↔ ¬b))) ∧
      (∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → ¬(i ∈ S ↔ j ∈ S) →
        ∃! P, P ∈ J ∧ both X r U (10^9*L) Z (f P) i j) := by
  intro U J W
  have hp' := part_label ht c h hk hb hp hs hd hS hg e hr hvar hL hD hvol
  choose! f hf using hp'
  have hy := smooth_score ht c h hk hb hp hs hS e hvar
  have hw := arc_span c h hk hb hp hs hg e
  have hc (P : Finset V) (hP : P ∈ J) := (hf P hP).2.1
  refine ⟨f,?_,?_⟩
  · intro P hP
    obtain ⟨hl,_,hv,hcost⟩ := hf P hP
    exact ⟨hl,hcost,fun i hi j hj he => recovers_side hv i j hi hj (hw.under i j he)⟩
  intro i hi j hj he hn
  obtain ⟨P,⟨hP,hn'⟩,hunique⟩ := Region.partition hy hw f hc hi hj he hn
  have hu (Q) (hQ : Q ∈ J) :=
    in_lists (hf Q hQ).2.2.1 hw hi hj he
  exact ⟨P,⟨hP,(hu P hP).mpr ⟨hn',hn⟩⟩,
    fun Q hQ => hunique Q ⟨hQ.1,((hu Q hQ.1).mp hQ.2).1⟩⟩

end LinearCycles.Kernel
end
