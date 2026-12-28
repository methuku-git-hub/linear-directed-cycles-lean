module

public import LinearCycles.PartCost

/-! The local description of one connected part of a cut, including
exceptional centers and a bit for comparing nearby scores. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}

instance (F : ℕ) : Inhabited (Label V F) := ⟨⟨∅,fun _ => none,∅,∅⟩⟩

structure Local {F : ℕ} (X : Digraph V) (r : ℕ) (A : Label V F) : Prop where
  inhabited : A.atSet.Nonempty
  linked : Linked X (42*r) A.atSet
  loc : Record.sites A.code ⊆ A.atSet
  high : A.high ⊆ A.atSet
  color : A.color ⊆ A.atSet
  token : ∀ a l b j, A.code a = some (l,b,some j) → j ∈ around X (3*r) a

end LinearCycles.Region

namespace LinearCycles.Kernel
open Finset DirectedCycles Prune Region Real
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z S : Finset V}

theorem smooth_score (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) (hS : S ⊆ Z)
    (e : V) (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4) :
    Smooth X Z S (arcWeight T Z e) B (fun v => score K Z B v S) := by
  refine ⟨?_,fun v => score_range c hk hb (by nlinarith) v hS,?_⟩
  · intro u v huv
    rcases huv with he|he
    · exact score_adj c hk hb hp hs hvar he hS
    rw [abs_sub_comm]
    exact score_adj c hk hb hp hs hvar he hS
  intro i hi he
  refine score_separates ht c h hk hb hp hs e hS i ?_
  exact le_of_not_gt fun hu => he ⟨hi,hu.le⟩

def cutPoints (K : Kernel V) (T : Triple V) (Z : Finset V) (B : ℝ) (e : V) (S : Finset V) :=
  special Z S (arcWeight T Z e) B (fun v => score K Z B v S)

theorem part_label (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) (hd : 0 < D) (hS : S ⊆ Z)
    {r : ℕ} (hg : Span X r K) (e : V) (hr : ∀ v, 99/100 ≤ reverseMass K D R v)
    (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4)
    {L : ℝ} (hL : 16 ≤ L) (hD : 2*10^9*L ≤ D/20)
    (hvol : ((around X (3*r) e).card : ℝ) ≤ exp L)
    (P : Finset V) (hP : P ∈ parts X r (cutPoints K T Z B e S)) :
    let U := decoder K D B R Z T e
    let z := fun v => score K Z B v S
    ∃ A : Label V (around X (3*r) e).card,
      Local X r A ∧ Carries X r P A ∧ Valid X r U (10^9*L) Z A S z ∧
      (A.atSet.card : ℝ) ≤ (16*Record.rate L (D/20)+1000/B) *
        portion (both X r U (10^9*L) Z A) Z (arcWeight T Z e) := by
  intro U z
  let W := arcWeight T Z e
  have hy := smooth_score ht c h hk hb hp hs hS e hvar
  obtain ⟨C,hc,he,hj,hc'⟩ := encode_region ht c h hk hb hp hs hd hS hg e hr hL hD
    hvol (supports P z) (Near X r P) (fragment X r S P)
    (fun v hv => (mem_filter.mp hv).2)
    (fun v hv a ha => ⟨v,(mem_filter.mp hv).1,mem_around.mp ha⟩) pays
  let A := Region.attach P Z S W B z C
  have hl : 0 < L := by linarith
  have h₀ : Carries X r P A := by
    refine represented hP (by positivity) C hc he ?_
    intro v a ha
    have ha' : a ∈ reps K D R v := by
      by_contra hn
      exact ha (by simp [decoder,hn])
    exact hg.under a v (mem_filter.mp ha').2.1
  have h₁ := attached_valid hP hy C hc h₀
  have hl' : Local X r A :=
    ⟨h₀.nonempty hP,h₀.linked hP,subset_union_left,filter_subset _ _,inter_subset_left,hj⟩
  refine ⟨A,hl',h₀,h₁,label_cost ?_ hb (weight_nonnegative h (by linarith) e) C
    hc' rfl h₁ h₀ (arc_span c h hk hb hp hs hg e)⟩
  unfold Record.rate; positivity

end LinearCycles.Kernel
end
