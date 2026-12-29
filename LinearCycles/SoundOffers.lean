module

public import LinearCycles.OfferRules

/-! Unsaturated offered cells avoid every incompatible pair and obey all the order bounds. The conclusion persists under further restrictions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

namespace Ledger
variable (L : Ledger I T V N D₂) {i j : I} {q t : T} {k : T ⊕ V}
variable {r : ℝ} (hr : 1 ≤ r) {y : I → Bool} {S : Finset I}
variable (a : OrderScale N D₂ n)

theorem order_bound (h : (L.products a.reserve.pos n).obeys y S) (hy : ∀ i ∈ S, y i = true)
    (k : T ⊕ V) : ∑ i ∈ S, L.weight i k < orderCap N := by
  have ht := residual_load (A := S) (n := n) unit
    (fun i => by simp [unit]) a.floor_pos a.order_pos
    (by unfold contactCut; positivity : 0 ≤ 10^10*contactCut N)
    (fun i k => L.active_nn i k y) (fun i k hh => ⟨L.active_floor hh,singleton_nonempty _⟩)
    (by
      intro i k
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show (Allocation.inside unit S).filter (fun j => i ∈ unit j) ⊆ {i}
          from fun j hj => mem_singleton.mpr (mem_singleton.mp (mem_filter.mp hj).2).symm)
        (fun j _ _ => L.active_nn j k y)) ?_
      rw [sum_singleton]
      exact L.active_upper _ _ _) a.overlap h k
  have he : Allocation.inside unit S = S := by ext; simp [Allocation.inside,unit]
  rw [he] at ht
  refine lt_of_eq_of_lt (sum_congr rfl (fun i hi => ?_)) ht
  rw [active,ite_eq_left (hy i hi)]

def Sound (S : Finset I) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, L.conflict i j < contactCut N) ∧
    ∀ k, ∑ i ∈ S, L.weight i k < orderCap N

theorem sound (h : (L.tests a).obeys y S) (hy : ∀ i ∈ S, y i = true) : L.Sound S := by
  obtain ⟨hp,ht⟩ := Rules.separate _ _ h
  exact ⟨fun i hi j hj => L.no_conflict a.contact_pos hp hi hj (hy i hi) (hy j hj),
    L.order_bound a ht hy⟩

variable [DecidableEq I]

def enforced (hr : 1 ≤ r) (a : OrderScale N D₂ n) :=
  (L.tests a).discard (coins I hr)

theorem remove (hx : (independent (coins I hr)).mass y ≠ 0) :
    ∃ w, Feasible (L.enforced hr a).uses (fun t => (L.enforced hr a).fee t y) w ∧
      ∀ S ⊆ (L.enforced hr a).survivors w, (∀ i ∈ S, y i = true) → L.Sound S := by
  obtain ⟨w,hw,he⟩ := (L.enforced hr a).remove y
  exact ⟨w,hw,fun S hs hy => L.sound a ((L.tests a).recover (coins I hr) hx
    ((L.enforced hr a).restrict he hs)) hy⟩

end Ledger

end LinearCycles.Sampling
end
