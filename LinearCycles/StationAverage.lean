module

public import LinearCycles.StationSum

/-! The expected weight through a pair over eligible turns is bounded by the weight over activated offers times the maximum eligibility probability. This removes the offer-size factor. -/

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

def expectation := averageLoad m.data.choiceLaw (m.stationSum v w)

theorem average_turn (q : Turn V) :
    (independent m.data.choiceLaw).mean (fun j =>
      if q ∈ m.data.eligible j then m.forTurn v w q else 0) ≤
      (200*10^10/offerSize s.size) * m.allowedValue v w q := by
  let f := fun l : Fin (options s.size) =>
    (if l ∈ m.data.indices q then (1:ℝ) else 0)*m.forTurn v w q
  have hh (j : V → Fin (options s.size)) :
      (if q ∈ m.data.eligible j then m.forTurn v w q else 0) = f (j q.1.2) := by
    simp only [m.data.indexed j,f,ite_mul,zero_mul,one_mul]
  simp_rw [hh]
  rw [coordinate_mean m.data.choiceLaw q.1.2 f]
  unfold f
  rw [Law.scale_right]
  by_cases ha : m.data.allowed q
  · rw [allowedValue,ite_eq_left ha]
    refine mul_le_mul_of_nonneg_right ?_ (m.turn_nn v w q)
    refine le_trans ?_ (m.data.chance q)
    unfold prob
    exact Law.mono _ fun l => by by_cases hl : l ∈ m.data.indices q <;> simp [hl]
  have hn (l : Fin (options s.size)) : l ∉ m.data.indices q := fun hl => ha (m.data.index_allowed hl)
  simp [hn,allowedValue,ha]

theorem average_bound :
    m.expectation v w ≤ 200*10^10*(m.offered v w / offerSize s.size) := by
  rw [expectation,← mean_load]
  rw [funext (m.station_total v w)]
  have hh (j : V → Fin (options s.size)) :
      m.eligibleSum v w j = ∑ q, if q ∈ m.data.eligible j then m.forTurn v w q else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  rw [funext hh,Law.sum]
  refine (sum_le_sum (fun q _ => m.average_turn v w q)).trans_eq ?_
  rw [← Finset.mul_sum,m.sum_allowed]
  ring

include he in
theorem average_pair (hr : 0 ≤ r) (hdist : best (walkMetric ht e s.p s.w) v w ≤ exp (-r)) :
    m.expectation v w ≤ 200*10^10*(pairCoefficient u C α γ₀ r + Sites.cutoff s.size (5*J₀)) :=
  (m.average_bound v w).trans (mul_le_mul_of_nonneg_left (m.offered_bound he hr hdist) (by norm_num))

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
