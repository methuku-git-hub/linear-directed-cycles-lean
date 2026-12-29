module

public import LinearCycles.SeededNext
public import LinearCycles.SeedChoice
public import LinearCycles.LiveBound

/-! Simultaneous individual controls for the rooted sums before and after the arc draw. The first experiment uses independent seeds. The second one uses the recorded table as fixed data. -/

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
variable {r : ℝ} (hf : ∀ b o, 0 ≤ f b o)
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M) (hi : ∀ b o, f b o ≤ expTest v ω t U z b o)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1)

    (hr : ReserveScale s.size) (h : StampScale s.p.radius s.size)
    {J₀ n : ℕ} {J : ℕ → Coordinate V}
    (s₁ : Stage (G.firstGuard hg hr (turnCosts a h)) s.p J n F₀ D₂)
    (he : Exponents J₀ d D₂ F₀)
    {x : Draw X s.turn.Ω}

include G in
theorem core_volume (v : V) : ((s.nearSites v).card:ℝ) ≤ exp ((s.size:ℝ)^10) :=
  (G.site_volume _).trans (exp_le_exp.mpr (pow_le_pow_right₀ G.scales.one (by decide)))

include G in
theorem index_budget {I : Type} [Fintype I] (hi : Fintype.card I ≤ 18) :
    (Fintype.card I:ℝ) ≤ exp ((s.size:ℝ)^15) := by
  have h₁ : (Fintype.card I:ℝ) ≤ 18 := by exact_mod_cast hi
  have h₂ : (18:ℝ) ≤ s.size := by exact_mod_cast (by have := G.scales.large; omega : 18 ≤ s.size)
  exact (h₁.trans (h₂.trans (le_self_pow₀ G.scales.one (by decide : 15 ≠ 0)))).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem entries_test (d : ℕ) :
    Reliable G.law (s.nearCoords v) (Guards.allowance s.size 3)
      (G.entries hf a ht' hv hi hg hr h s₁ d) := by
  refine G.table_tests (m := 1) (G.rowPass hf a ht' hv hi hg hr h s₁ d) (s.rows v d) ?_
  intro r i
  let k := rowKey v d r i
  have hc : Carried (charge v d D₂ hf k) := rooted_carried _
  unfold rowPass
  refine Reliable.whenever _ fun hl => ?_
  exact s₁.pass_test _ hc ((s.atRow v d r i).housed hl) (G.arc_window hg hr a h v) (G.core_volume v)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n' : ℕ} {ρ' δ' : ℝ} {E' : Experiment (G.offerLaw ι) V ρ' δ' s.size}
    {J' : ℕ → ι} (s₂ : Stage E' s.p J' n' F₀ D₂) {y : ι → Bool}
    (hs : G.entries hf a ht' hv hi hg hr h s₁ d x)

theorem next_entries_test {S : Finset ι} (hw : E'.withinSites S (s.nearSites v)) :
    Reliable (G.offerLaw ι) S (Guards.allowance s.size 3)
      (G.nextEntries hf a ht' hv hi hg hr h s₁ s₂ hs) := by
  unfold nextEntries
  refine Reliable.across (m := 2) (s.tableAt v x) _ ?_ (G.table_bound v x)
  intro r hm
  refine Reliable.all_indices (m := 1) _ ?_ (G.index_budget (s.rows v d r))
  intro i
  refine Reliable.whenever _ fun hl => ?_
  have hc : Carried (charge v d D₂ hf (rowKey v d r i)) := rooted_carried _
  exact s₂.pass_test _ (hc.after s₁ x) ((s.atRow v d r i).housed hl) hw (G.core_volume v)



end Network
end Selection

end LinearCycles.Pieces
end
