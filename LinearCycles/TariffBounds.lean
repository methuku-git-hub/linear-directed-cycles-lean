module

public import LinearCycles.TariffFloor

/-! Column estimates use the residual bound outside the flags of each individual turn. Total charges use the bound for a full turn. -/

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
variable {R₀ : Bool → Finset (Arc V)} (w : ExitWiring R₀)
  (a₀ : PartnerScale s.size) (hd : G.FirstDraw c D₂ n x R₀)
variable {q t : Turn V} {k : Turn V ⊕ V}

theorem tariff_symm (hq : q ∈ G.pool c x A) (ht : t ∈ G.pool c x A) :
    G.tariff c x A q (.inl t) = G.tariff c x A t (.inl q) := by
  rw [tariff,tariff,ite_eq_left hq,ite_eq_left ht,clipped_sym]

theorem tariff_shared (hqt : ¬ Disjoint (ends q) (ends t)) : G.tariff c x A q (.inl t) = 0 := by
  have hn : 0 ≤ contactCut s.size := by unfold contactCut; positivity
  simp [tariff,clipped,pairCharge,hqt,min_eq_left hn]

theorem tariff_pair (hq : q ∈ G.pool c x A) :
    ∑ t ∈ G.pool c x A, G.tariff c x A t (.inl q) ≤ partnerCap s.size := by
  refine le_trans ?_ ((G.in_pool c).mp hq).2.2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (G.pool_inside c x A)
    (fun _ _ _ => clipped_nn (G.payment_nn c x) _ _))
  refine sum_le_sum fun t _ => ?_
  rw [tariff,ite_eq_left hq,clipped_sym]

theorem tariff_total (hq : q ∈ G.pool c x A) :
    ∑ k, G.tariff c x A q k ≤ 2*degreeScale s.size := by
  rw [Fintype.sum_sum_type,two_mul]
  obtain ⟨h₁,h₂,h₃⟩ := partner_column G.scales.one
  apply add_le_add
  · simp only [tariff,← sum_filter,filter_mem_eq_inter,univ_inter]
    refine le_trans ?_ ((G.tariff_pair c hq).trans (h₁.trans h₂))
    exact sum_le_sum fun t _ => by rw [tariff,ite_eq_left hq,clipped_sym]
  refine le_trans ?_ ((G.outside_total c x q).trans h₃)
  exact sum_le_sum fun _ _ => min_le_left _ _

include hs in
theorem tariff_column (hd : G.FirstDraw (turnCosts a h) D₂ n x R₀) (k : Turn V ⊕ V) :
    ∑ q ∈ G.pool (turnCosts a h) x (unionArcs R₀),
        G.tariff (turnCosts a h) x (unionArcs R₀) q k ≤ columnCap s.size := by
  cases k with
  | inl t =>
    by_cases ht : t ∈ G.pool (turnCosts a h) x (unionArcs R₀)
    · exact (G.tariff_pair _ ht).trans (partner_column G.scales.one).1
    simp only [tariff,ite_eq_right ht,sum_const_zero]
    unfold columnCap degreeScale residualCap
    positivity
  | inr v =>
    let A := unionArcs R₀
    let c := turnCosts a h
    have hu : ∑ q ∈ Allocation.inside ends A, G.outside c x q v ≤ columnCap s.size := by
      have he := G.residual a h hs (G.small_of_pass c hd.rows)
        (hd.accepted A (Subset.refl _)).product v
      rw [columnCap,mul_comm]
      unfold outside
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right he.le G.degree_pos.le
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (G.pool_inside c x A)
      (fun q _ _ => (G.outside_range c x q v).1)).trans hu)
    exact sum_le_sum fun _ _ => min_le_left _ _

end Network
end Selection

end LinearCycles.Pieces
end
