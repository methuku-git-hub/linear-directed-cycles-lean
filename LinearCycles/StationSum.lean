module

public import LinearCycles.MatchingLaw
public import LinearCycles.TurnPairSum
public import LinearCycles.StationPrice

/-! Express the eligible pair weight as a sum of independent contributions, one per center. The uniform bound holds for every matching index at each center. -/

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
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace CheckedDraws
variable {G hs hg ht'} (m : G.CheckedDraws hs hg ht' d J₀)
    {I : Type} {U : Finset I} {z : I → V} {r : ℝ}
open Sites Cascade
variable {q : Turn V} {w : V}
variable (v w : V) (j : V → Fin (options s.size))

def stationSum (a : V) (l : Fin (options s.size)) :=
  ∑ q : Turn V, if q.1.2 = a ∧ l ∈ m.data.indices q then m.forTurn v w q else 0

theorem station_nonneg (a : V) (l : Fin (options s.size)) : 0 ≤ m.stationSum v w a l :=
  sum_nonneg fun q _ => by split <;> [exact m.turn_nn v w q; exact le_rfl]

def eligibleSum := ∑ q ∈ m.data.eligible j, m.forTurn v w q

theorem station_total : totalLoad (m.stationSum v w) j = m.eligibleSum v w j := by
  unfold totalLoad stationSum eligibleSum
  rw [sum_comm,← univ_inter (m.data.eligible j),← filter_mem_eq_inter,Finset.sum_filter]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single q.1.2]
  · simp only [m.data.indexed j,true_and]
  · intro a _ ha
    simp [Ne.symm ha]
  simp

include he in
theorem station_upper (a : V) (l : Fin (options s.size)) :
    m.stationSum v w a l ≤ stationPrice s.size d := by
  let A := univ.filter fun q : Turn V => q.1.2 = a ∧ l ∈ m.data.indices q
  have hh : A ⊆ m.data.turnsAt a := by
    intro q hq
    obtain ⟨rfl,hl⟩ := (mem_filter.mp hq).2
    exact m.data.eligible_at (fun _ => l) ((m.data.indexed _).mpr hl)
  have hu : (A.card:ℝ) ≤ (3*(s.size:ℝ)^100)^2*10^10 := by
    exact_mod_cast (card_le_card hh).trans (m.data.turn_count a)
  unfold stationSum
  rw [← sum_filter]
  refine (sum_le_sum (s := A) (fun q _ => m.per_turn he v w q)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hu (by unfold cutoff; positivity)

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
