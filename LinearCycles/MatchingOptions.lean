module

public import LinearCycles.SecondChoice
public import LinearCycles.SymmetricRoute

/-! Eligibility of a turn only depends on the matching chosen at the end of its first arc. Each allowable cell occurs at most once among the matching indices. -/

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
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
namespace Staged
open Equiv
variable {G hs} (m : G.Staged hs)
open Cascade
variable {q : Turn V} (j : V → Fin (options s.size))

def indices (q : Turn V) :=
  univ.filter fun l : Fin (options s.size) => q ∈ m.eligible (fun _ => l)

theorem used_at {i : ↥m.table} {l : Fin (options s.size)} (hq : q ∈ m.book.allow i)
    (he : j q.1.2 = l) : i ∈ m.picked j ↔ i ∈ m.picked (fun _ => l) := by
  have hh : j (finish i.val.1) = l := by rw [m.station_ok i q hq] at he; exact he
  refine (m.assigned.matching.selected_iff (i := i) j).trans
    (Iff.trans ?_ (m.assigned.matching.selected_iff (i := i) (fun _ => l)).symm)
  rw [hh]

theorem indexed : q ∈ m.eligible j ↔ j q.1.2 ∈ m.indices q := by
  simp only [indices,mem_filter,mem_univ,true_and,eligible,Ledger.eligible,mem_biUnion]
  exact exists_congr fun i => and_congr_left fun h => m.used_at j h rfl

theorem mem_indices {l : Fin (options s.size)} (hl : l ∈ m.indices q) :
    ∃ i ∈ m.picked (fun _ => l), q ∈ m.book.allow i := by
  simpa only [indices,mem_filter,mem_univ,true_and,eligible,Ledger.eligible,mem_biUnion] using hl

set_option maxHeartbeats 600000 in
theorem index_count (q : Turn V) : (m.indices q).card ≤ 10^10 := by
  let B := univ.filter fun i : ↥m.table => q ∈ m.book.allow i
  let C := fun i : ↥m.table => univ.filter fun l : Fin (options s.size) =>
    i.val ∈ played m.assigned.matching.kept (m.assigned.matching.choices.perm l)
  have hh : m.indices q ⊆ B.biUnion C := by
    intro l hl
    obtain ⟨i,hi,hq⟩ := m.mem_indices hl
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hq⟩,mem_filter.mpr
      ⟨mem_univ _,(m.assigned.matching.selected_iff (fun _ => l)).mp hi⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  have he : ∑ i ∈ B, (C i).card ≤ ∑ _ ∈ B, 1 :=
    sum_le_sum fun i _ => m.assigned.matching.one_index i
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  exact he.trans (bundle_count m.wiring m.table q)

def allowed (q : Turn V) := ∃ i : ↥m.table, q ∈ m.book.allow i ∧ m.y i

theorem index_allowed {l : Fin (options s.size)} (hl : l ∈ m.indices q) : m.allowed q := by
  obtain ⟨i,hi,hq⟩ := m.mem_indices hl
  exact ⟨i,hq,m.used (fun _ => l) i hi⟩

theorem available_record (hq : m.allowed q) : ∃ z, m.frozen q = some z := by
  obtain ⟨i,hi,_⟩ := hq
  obtain ⟨z,hz,_⟩ := G.board_records hs.ready hs.stamps hs.products m.wiring m.first hi
  exact ⟨z,hz⟩

end Staged


end Network
end Selection

end LinearCycles.Pieces
end
