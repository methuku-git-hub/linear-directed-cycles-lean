module

public import LinearCycles.SeededMinor

/-! For the second experiment we need only the same local table. Positive probability for any linked event forces a realized first record on its own turn. -/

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
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n' : ℕ} {ρ' δ' : ℝ} {E' : Experiment (G.offerLaw ι) V ρ' δ' s.size}
    {J' : ℕ → ι} (s₂ : Stage E' s.p J' n' F₀ D₂) {y : ι → Bool}
    (hs : G.entries hf a ht' hv hi hg hr h s₁ d x)

def nextEntries (y : ι → Bool) :=
  ∀ r, ∀ hm : r ∈ s.tableAt v x, ∀ i : s.Row v d r,
    ∀ hl : (s.atRow v d r i).sites.site v ≠ 0,
      s₂.passed (s₁.after_ready (start_rows hf a ht' hv hi (rowKey v d r i)).toStarts (hs r hm i hl)) y

variable {Z' : Type} [Fintype Z'] {idx : Z' → s.Keys v d}
  {H' : Events (G.offerLaw ι) Z'} {L : ℝ} (hl : Stage.linked (G.firstEvents v d) H' x idx L)

include hl in
theorem from_link {l : Z'} (hy : (independent (G.offerLaw ι)).mass y ≠ 0)
    (hu : H'.value l y ≠ 0) :
    Sampling.record G.Z G.weight G.T (idx l).1 x = some (idx l).2.1 := by
  have hp := mul_pos (lt_of_le_of_ne ((independent (G.offerLaw ι)).nonneg y) hy.symm)
    (lt_of_le_of_ne (H'.nonneg l y) hu.symm)
  have hh : 0 < (independent (G.offerLaw ι)).mean (H'.value l) :=
    hp.trans_le (single_le_sum (f := fun z => (independent (G.offerLaw ι)).mass z * H'.value l z)
      (fun z _ => mul_nonneg ((independent (G.offerLaw ι)).nonneg _) (H'.nonneg _ _)) (mem_univ y))
  have hm : 0 < Stage.fiberWeight idx
      (fun j => (independent (G.offerLaw ι)).mean (H'.value j)) (idx l) :=
    hh.trans_le (single_le_sum (f := fun j => (independent (G.offerLaw ι)).mean (H'.value j))
      (fun j _ => Law.ge_zero _ (H'.nonneg _)) (by simp))
  exact G.event_occurs (right_ne_zero_of_mul (hm.trans_le (hl (idx l))).ne')

include he hl in
theorem next_minor (hx : (independent G.law).mass x ≠ 0)
    (hy : G.nextEntries hf a ht' hv hi hg hr h s₁ s₂ hs y) :
    Stage.liveMinor E' J' n' F₀ d H' (s₁.incoming (charge v d D₂ hf) x idx) y := by
  rintro j hj A l ⟨w,hw,_,he'⟩
  let k := idx l
  by_cases ht : (s.lists v d k).site v ≠ 0
  · have hh := G.found hx (G.from_link hl hw he') (i := k.2.2.val) ht (y := x) rfl
    exact s₁.second_strong s₂ he (start_rows hf a ht' hv hi k)
      (G.row_passed hf a ht' hv hi hg hr h s₁ hs k hh ht) (hy k.2.1 hh k.2.2 ht) hj.le A
  have hz (o : (s.coreOf v d k).words) : (charge v d D₂ hf k o).value A = 0 :=
    le_antisymm (le_of_not_gt fun hp => ht (root_site hf hi hp)) ((charge v d D₂ hf k o).nonneg _)
  have ht' (o : (s.coreOf v d k).words) :
      (s₁.incoming (charge v d D₂ hf) x idx l o).value A = 0 := by
    change (s₁.after (charge v d D₂ hf k) x o).value A = 0
    simp only [Stage.after,Stage.deliver,Prices.pass,Prices.adjusted,Law.weight,hz,zero_mul,mul_zero]
  rw [Stage.zero_current ht']
  unfold strongCost Sites.cutoff
  positivity


end Network
end Selection

end LinearCycles.Pieces
end
