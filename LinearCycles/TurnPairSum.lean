module

public import LinearCycles.MatchingOptions
public import LinearCycles.TurnPairValue
public import LinearCycles.StationCount

/-! Collapsing the configuration index to its actual record counts each allowed turn once. Every center with a nonzero contribution is near the strong root. -/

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

def allowedValue (v w : V) (q : Turn V) :=
  if m.data.allowed q then m.forTurn v w q else 0

theorem sum_allowed (v w : V) : (∑ q, m.allowedValue v w q) = m.offered v w := by
  conv_rhs => rw [offered,Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_sigma]
  unfold allowedValue forTurn
  by_cases hh : m.data.allowed q
  · obtain ⟨z,hz⟩ := m.data.available_record hh
    rw [ite_eq_left hh,hz,sum_eq_single z]
    · unfold Staged.allowed at hh
      simp [Sampling.permitted,hz,hh,coreOf]
    · intro z' _ hne
      simp [Sampling.permitted,hz,Ne.symm hne]
    simp
  rw [ite_eq_right hh]
  unfold Staged.allowed at hh
  simp [Sampling.permitted,hh]

theorem near_center (hq : m.forTurn v w q ≠ 0) :
    ReachWithin (undirected X) (24*s.size^4) v q.1.2 := by
  unfold forTurn at hq
  cases hz : m.data.frozen q with
  | none => simp [hz] at hq
  | some z =>
    rw [hz] at hq
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨o,_,ho⟩ := exists_ne_zero_of_sum_ne_zero hi
    have hu := lt_of_le_of_ne (m.nonnegative (s.atRow v d z i) o) (left_ne_zero_of_mul ho).symm
    have hv := m.seen hu (v := v) (left_ne_zero_of_mul (right_ne_zero_of_mul ho))
    have hr := G.saved _ _ q z hz
    have ht := G.tails_close (i := i.val) m.data.first.support hr hv q.1
      ((ends_pair q q.1).mpr (.inl rfl))
    have hs := short_arc s.turn.paths G.frame G.rates m.data.first.support (active_pair hr).2.1
    exact (ht.trans hs).mono (by omega)

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
