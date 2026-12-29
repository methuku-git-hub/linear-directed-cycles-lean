module

public import LinearCycles.AllFirst

/-! For each root impose every conditional test on the same draw of offers. Apply the comparison tests to all retained turns and the pair tests to the turns allowed by an activated offer. -/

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
open Guards Law
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1)

    (hr : ReserveScale s.size) (h : StampScale s.p.radius s.size)
    {J₀ n : ℕ} {J : ℕ → Coordinate V}
    (s₁ : Stage (G.firstGuard hg hr (turnCosts a h)) s.p J n F₀ D₂)
    (he : Exponents J₀ d D₂ F₀)
    {x : Draw X s.turn.Ω}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n' : ℕ} {ρ' δ' : ℝ} {E' : Experiment (G.offerLaw ι) V ρ' δ' s.size}
    {J' : ℕ → ι} (s₂ : Stage E' s.p J' n' F₀ D₂) {y : ι → Bool}
variable (out : Turn V → Option s.turn.Ω) (allow : ι → Finset (Turn V))
    (hx : (independent G.law).mass x ≠ 0) (hs : G.retained x out)
    (hd : sparse G.Z (degreeScale s.size) x) (ho : rightBlock J)
    (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10)
    (hd' : δ' ≤ 1/10) (ha : G.allFirst a ht' hg hr h s₁ d J₀ v x)

def allSecond (y : ι → Bool) :=
  G.nextCoreTests a ht' hg hr h s₁ s₂ ha.1 y ∧
  (∀ A, ∀ hA : A ∈ s.localLists M v, G.laterTests (expTest_nn v ω t A Prod.snd)
    a ht' (local_visits hA) (fun _ _ => le_rfl) hg hr h s₁ s₂
      (ha.2.1 A hA) (G.undivided ι out v d) id y) ∧
  ∀ w, ∀ hw : w ∈ s.nearSites v, G.laterTests (pairTest_nn v w) a ht' (s.no_visits ht'.nonneg)
    (pair_le_exp ht'.pos.le v w ω ∅ (fun _ : Unit => e)) hg hr h s₁ s₂
      (ha.2.2 w hw) (G.byOffer out allow v d) Prod.snd y

include he hx hs hd ho hc hd' in
theorem all_second {S : Finset ι} (hw : E'.withinSites S (s.nearSites v))
    (hb : G.localized v d (G.byOffer out allow v d) Prod.snd S) :
    Reliable (G.offerLaw ι) S (Guards.allowance s.size 8)
      (G.allSecond a ht' hg hr h s₁ s₂ out allow ha) := by
  refine Reliable.combine G.scales.one
    (G.next_core_test a ht' hg hr h s₁ s₂ (exponents_large he) hd' ha.1 hw)
    (Reliable.lower (Reliable.combine (m := 5) G.scales.one ?_ ?_) (by decide))
  · refine Reliable.across (m := 4) (s.localLists M v) _ ?_
      (comparison_count G.scales.large (G.core_volume v))
    intro A hA
    have hp := G.initial_pass (expTest_nn v ω t A Prod.snd)
      a ht' (local_visits hA) (fun _ _ => le_rfl) hg hr h s₁ he ho hx hd (ha.2.1 A hA)
    exact G.later_test (expTest_nn v ω t A Prod.snd)
      a ht' (local_visits hA) (fun _ _ => le_rfl) hg hr h s₁ he s₂ (ha.2.1 A hA)
      (G.fixed_transfer out hs v d) (by unfold degreeScale; positivity) le_rfl hp hd' hw
      (G.fixed_local out S v d)
  refine Reliable.across (m := 4) (s.nearSites v) _ ?_
    ((G.core_volume v).trans (exp_le_exp.mpr (pow_le_pow_right₀ G.scales.one (by decide))))
  intro w hw'
  have hp := G.initial_pass (pairTest_nn v w) a ht' (s.no_visits ht'.nonneg)
    (pair_le_exp ht'.pos.le v w ω ∅ (fun _ : Unit => e)) hg hr h s₁ he ho hx hd (ha.2.2 w hw')
  exact G.later_test (pairTest_nn v w) a ht' (s.no_visits ht'.nonneg)
    (pair_le_exp ht'.pos.le v w ω ∅ (fun _ : Unit => e)) hg hr h s₁ he s₂ (ha.2.2 w hw')
    (G.offered_transfer out allow hs hc v d) (by norm_num) G.cost_le hp hd' hw hb



end Network
end Selection

end LinearCycles.Pieces
end
