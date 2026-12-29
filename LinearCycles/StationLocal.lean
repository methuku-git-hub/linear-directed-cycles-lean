module

public import LinearCycles.StationSum

/-! A station can affect a pair only when a contributing turn lies near its first site. If the second site lies outside the local ball then even the unrestricted sum on eligible turns is zero. -/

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

theorem pair_sum_form :
    m.eligibleSum v w j = ∑ q, if j q.1.2 ∈ m.data.indices q then m.forTurn v w q else 0 := by
  unfold eligibleSum
  rw [← univ_inter (m.data.eligible j),← filter_mem_eq_inter,Finset.sum_filter]
  exact sum_congr rfl fun q _ => by simp only [m.data.indexed]

theorem near_read : DependsOn m.data.choiceLaw (region X (s.size^4) id {v}) (m.eligibleSum v w) := by
  intro j k _ _ h
  rw [m.pair_sum_form,m.pair_sum_form]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : m.forTurn v w q = 0
  · simp [hq]
  have he : q.1.2 ∈ region X (s.size^4) id {v} :=
    mem_filter.mpr ⟨mem_univ _,v,mem_singleton_self _,(m.near_center hq).mono (by omega)⟩
  rw [h _ he]

theorem outside_zero (hw : w ∉ s.nearSites v) : m.eligibleSum v w j = 0 := by
  have hh (b : s.Core) : m.pairValue v w b = 0 := not_ne_iff.mp (mt m.local_pair hw)
  refine sum_eq_zero fun q _ => ?_
  unfold forTurn
  split <;> simp [hh]

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
