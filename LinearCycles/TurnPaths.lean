module

public import LinearCycles.PathMixture

/-! An outcome of the full walk from one joining vertex to the next remembers its two coin choices and all intermediate endpoints. The average number of kernel steps is four. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Paths
variable (P : Paths X K A)

abbrev Side (V A : Type) := A ⊕ (V × A × V × A × A)
abbrev Passage (V A : Type) := V × Side V A × Side V A

def side : Paths X (Q K) (Side V A) := P.coin (P.join (P.join P))
def passage : Paths X (two (Q K)) (Passage V A) := P.side.join P.side

def sideCost (V : Type) (f : A → ℝ) : Side V A → ℝ :=
  Sum.elim f (added f (added f f))

def passageCost (V : Type) (f : A → ℝ) : Passage V A → ℝ :=
  added (sideCost V f) (sideCost V f)

omit [Fintype A] [Fintype B] [Fintype V] in
theorem added_nn {f : A → ℝ} {g : B → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (z : V × A × B) : 0 ≤ added f g z := add_nonneg (hf _) (hg _)

omit [Fintype A] [Fintype V] in
theorem side_nn {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (z : Side V A) : 0 ≤ sideCost V f z := by
  rcases z with a|b
  · exact hf _
  exact added_nn hf (added_nn hf hf) b

theorem side_bill {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) :
    P.side.bill (sideCost V f) ≤ 2*P.bill f := by
  refine (P.coin_bill (P.join (P.join P)) f (added f (added f f))).trans_le ?_
  linarith only [P.join_bill P hf hf,P.join_bill (P.join P) hf (added_nn hf hf)]

theorem passage_bill {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) :
    P.passage.bill (passageCost V f) ≤ 4*P.bill f := by
  exact (P.side.join_bill P.side (side_nn hf) (side_nn hf)).trans
    (by linarith only [P.side_bill hf])

theorem side_loss : P.side.loss ≤ 2*P.loss := by
  refine (P.coin_loss (P.join (P.join P))).trans_le ?_
  linarith only [P.join_loss P,P.join_loss (P.join P)]

theorem passage_loss : P.passage.loss ≤ 4*P.loss :=
  (P.side.join_loss P.side).trans (by linarith only [P.side_loss])

end Paths

end LinearCycles.Sampling
end
