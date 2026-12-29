module

public import LinearCycles.GuardLocation
public import LinearCycles.MarkAllowance

/-! After revealing the turn seeds we count only records in the nearby table of turns and endpoint pairs. A seed contributes at most one record to each entry, even when there are many translating automorphisms. -/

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
open Law Region

def queries (v : V) : Finset (Turn V × V × V) :=
  let A := s.nearSites v ×ˢ s.nearSites v
  (A ×ˢ A) ×ˢ A

def tableAt (v : V) (x : Draw X s.turn.Ω) : Finset s.turn.Ω :=
  (s.queries v).biUnion fun q => (seeds x q.1 q.2).toFinset

variable {s} {x y : Draw X s.turn.Ω} {z : s.turn.Ω}

theorem in_table {q : Turn V} {p : V × V} (hq : (q,p) ∈ s.queries v)
    (hz : seeds x q p = some z) : z ∈ s.tableAt v x := by
  refine mem_biUnion.mpr ⟨(q,p),hq,?_⟩
  simp [hz]

theorem same_table (he : Agree (s.seedCoords v) x y) :
    s.tableAt v x = s.tableAt v y := by
  apply biUnion_congr rfl
  intro q hq
  have hh : q.1.1.1 ∈ s.nearSites v :=
    (mem_product.mp (mem_product.mp (mem_product.mp hq).1).1).1
  have hi : Sum.inr q.1 ∈ s.seedCoords v :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v,mem_singleton_self _,
      (mem_around.mp hh).mono (by omega)⟩,q.1,rfl⟩
  simp only [seeds,he _ hi]

theorem table_card (v : V) (x : Draw X s.turn.Ω) :
    (s.tableAt v x).card ≤ (s.nearSites v).card ^ 6 := by
  refine le_trans card_biUnion_le (le_trans (b := ∑ _q ∈ s.queries v, 1) ?_ ?_)
  · refine sum_le_sum fun q _ => ?_
    cases seeds x q.1 q.2 <;> simp
  simp only [queries,card_product,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  exact le_of_eq (by ring)

namespace Network
variable (G : s.Network γ γ₀ τ ξ)
include G in
theorem table_bound (v : V) (x : Draw X s.turn.Ω) :
    ((s.tableAt v x).card:ℝ) ≤ exp ((s.size:ℝ)^15) := by
  refine (Nat.cast_le.mpr (table_card v x)).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) (G.site_volume v) 6).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [power_pay (k := 7) (l := 15) G.scales.large (by decide),
    show 0 ≤ (s.size:ℝ)^7 by positivity]


end Network
end Selection

end LinearCycles.Pieces
end
