module

public import LinearCycles.BoardFit
public import LinearCycles.ContactFloor

/-! Use clipped contacts against successful turns and clipped site charges outside the reservations of both arcs. -/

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

def pool (x : Draw X s.turn.Ω) (A : Finset (Arc V)) := univ.filter (G.fit c x A)

theorem in_pool : q ∈ G.pool c x A ↔ G.fit c x A q := by simp [pool]

theorem pool_inside (x : Draw X s.turn.Ω) (A : Finset (Arc V)) :
    G.pool c x A ⊆ Allocation.inside Tests.ends A := by
  let : DecidableEq (Arc V) := fun _ _ => Classical.propDecidable _
  exact fun _ hq => mem_filter.mpr ⟨mem_univ _,((G.in_pool c).mp hq).1⟩

def outside (x : Draw X s.turn.Ω) (q : Turn V) (v : V) :=
  G.fees c q v x * degreeScale s.size

def tariff (x : Draw X s.turn.Ω) (A : Finset (Arc V)) (q : Turn V) :
    Turn V ⊕ V → ℝ
  | .inl t => if t ∈ G.pool c x A then clipped s.size (G.payment c x) q t else 0
  | .inr v => min (G.outside c x q v) (contactCut s.size)

theorem outside_range (x : Draw X s.turn.Ω) (q : Turn V) (v : V) :
    0 ≤ G.outside c x q v ∧ G.outside c x q v ≤ G.payment c x q v := by
  refine ⟨mul_nonneg (G.fees_nn c q v x) G.degree_pos.le,?_⟩
  exact (le_div_iff₀ G.degree_pos).mp
    (thin_range (G.flagged c) G.degree_pos.le c.nn q v x).2

theorem outside_total (x : Draw X s.turn.Ω) (q : Turn V) :
    ∑ v, G.outside c x q v ≤ turnCap s.size := by
  refine (sum_le_sum (fun v _ => (G.outside_range c x q v).2)).trans ?_
  simp only [payment,Sampling.load]
  cases Sampling.record G.Z G.weight G.T q x with
  | none => simp only [Paths.extend,sum_const_zero]; unfold turnCap; positivity
  | some z => exact c.total z

theorem tariff_nn (q : Turn V) (k : Turn V ⊕ V) : 0 ≤ G.tariff c x A q k := by
  cases k with
  | inl t =>
    rw [tariff]
    split
    · exact clipped_nn (G.payment_nn c x) _ _
    exact le_rfl
  | inr v =>
    rw [tariff]
    exact le_min (G.outside_range c x q v).1 (by unfold contactCut; positivity)

theorem tariff_le (q : Turn V) (k : Turn V ⊕ V) : G.tariff c x A q k ≤ contactCut s.size := by
  cases k with
  | inl t =>
    rw [tariff]
    split
    · exact min_le_right _ _
    unfold contactCut; positivity
  | inr v => rw [tariff]; exact min_le_right _ _

end Network
end Selection

end LinearCycles.Pieces
end
