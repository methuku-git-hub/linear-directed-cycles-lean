module

public import LinearCycles.ArcRules
public import LinearCycles.RuleDeletion

/-! One deletion gives all four capacities simultaneously. The surviving flags are disjoint and every unreserved site has small total cost from the saved turns whenever all row tests pass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (hr : ReserveScale s.size)
  (c : s.Costs)
open Allocation
variable {n : ℕ} {x : Draw X s.turn.Ω} {A : Finset (Arc V)}
variable (hs : ProductScale s.size D₂ n)
variable (ha : ArcBudget s.size) (htau : τ ≤ 1/10^40)

structure Accepted (D₂ n : ℕ) (x : Draw X s.turn.Ω) (A : Finset (Arc V)) : Prop where
  separated : (G.ties c).obeys x A
  fewFailures : G.failures.obeys x A
  fewContacts : (G.contacts c).obeys x A
  product : G.productLimit c D₂ n x A

theorem accepted (hb : (G.rules c D₂ n).obeys x A) : G.Accepted c D₂ n x A := by
  obtain ⟨ht,hc⟩ := Rules.separate _ _ hb
  obtain ⟨ht,hf⟩ := Rules.separate _ _ ht
  obtain ⟨hc,hp⟩ := Rules.separate _ _ hc
  exact ⟨ht,hf,hc,hp⟩

def activeRules (D₂ n : ℕ) := (G.rules c D₂ n).discard G.law

theorem remove (D₂ n : ℕ) (hx : (Law.independent G.law).mass x ≠ 0) :
    ∃ w, Feasible (G.activeRules c D₂ n).uses (fun i => (G.activeRules c D₂ n).fee i x) w ∧
      ∀ A ⊆ (G.activeRules c D₂ n).survivors w, G.Accepted c D₂ n x A := by
  obtain ⟨w,hw,hk⟩ := (G.activeRules c D₂ n).remove x
  exact ⟨w,hw,fun _ hA => G.accepted c ((G.rules c D₂ n).recover G.law hx
    ((G.activeRules c D₂ n).restrict hk hA))⟩

theorem reservation_disjoint (hp : G.Accepted c D₂ n x A)
    {i j : Arc V} (hi : i ∈ A) (hj : j ∈ A) (hd : i ≠ j) :
    Disjoint (G.flagged c i (choices x i)) (G.flagged c j (choices x j)) :=
  pair_disjoint (R := fun b => G.flagged c b (choices x b)) hp.separated hi hj hd

theorem surviving_contacts (hp : G.Accepted c D₂ n x A) {j : Arc V} (hj : j ∈ A) :
    (∑ q, ∑ t, if j ∈ ends q ∪ ends t ∧ ends q ∪ ends t ⊆ A then
      pairCharge ends (fun i v => G.allFees c i v x) q t else 0) ≤ pairCap s.size := by
  have := zero_lt_one.trans_le G.scales.one
  have hu := pair_limit ends (A := A) (y := fun i v => G.allFees c i v x)
    (by unfold pairCap; positivity : 0 < pairCap s.size) hp.fewContacts hj
  refine le_trans (sum_le_sum fun q _ => sum_le_sum fun t _ => ?_) hu
  simp only [mem_union,union_subset_iff]
  split_ifs <;> exact le_rfl

theorem surviving_failures (hp : G.Accepted c D₂ n x A) {j : Arc V} (hj : j ∈ A) :
    (∑ q with j ∈ ends q ∧ ends q ⊆ A, broken G.Z G.weight G.T q x) ≤ degreeScale s.size/10^28 := by
  have := zero_lt_one.trans_le G.scales.one
  apply (div_le_one (by unfold degreeScale; positivity : 0 < degreeScale s.size/10^28)).mp
  rw [Finset.sum_div]
  have hu := hp.fewFailures j hj
  rw [Finset.sum_filter] at hu ⊢
  simp only [failures,failureCost] at hu
  refine le_trans (sum_le_sum fun q _ => ?_) hu
  have hh (p : Prop) (d₁ d₂ : Decidable p) (z : ℝ) :
      @ite ℝ p d₁ z 0 ≤ @ite ℝ p d₂ z 0 := by rw [Subsingleton.elim d₁ d₂]
  exact hh _ _ _ _

def savedTurns (x : Draw X s.turn.Ω) (A : Finset (Arc V)) (q : Turn V) :=
  if ends q ⊆ A then Sampling.record G.Z G.weight G.T q x else none

theorem saved (x : Draw X s.turn.Ω) (A : Finset (Arc V)) : G.retained x (G.savedTurns x A) := by
  intro q z hz
  unfold savedTurns at hz
  split at hz
  · exact hz
  contradiction

theorem saved_inside (q : Turn V) (z : s.turn.Ω) (hz : G.savedTurns x A q = some z) :
    ends q ⊆ A := by
  by_contra hn
  simp [savedTurns,hn] at hz

include hs in
theorem surviving_residual (hp : G.Accepted (turnCosts a h) D₂ n x A)
    (hv : ∀ b v, ¬ G.overloaded (turnCosts a h) b v x) :
    Residual (turnCosts a h) ((G.firstGuard hg hr (turnCosts a h)).allSites x) (G.savedTurns x A) :=
  G.after_product a h hg hr hs (G.small_of_pass (turnCosts a h) hv) hp.product
    (G.saved x A) (fun q z hz => G.saved_inside q z hz)

end Network
end Selection

end LinearCycles.Pieces
end
