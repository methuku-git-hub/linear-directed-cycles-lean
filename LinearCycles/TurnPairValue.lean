module

public import LinearCycles.DrawPairs

/-! Group the weights of the strong-root families by the ordered pair of arcs. Each realized turn contributes at most eighteen families, also when a site is repeated. -/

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

def forTurn (v w : V) (q : Turn V) :=
  match m.data.frozen q with
  | none => 0
  | some z => ∑ i : s.Row v d z, m.pairValue v w (s.atRow v d z i)

theorem turn_nn (v w : V) (q : Turn V) : 0 ≤ m.forTurn v w q := by
  unfold forTurn
  split
  · exact le_rfl
  exact sum_nonneg fun _ _ => m.pair_nonneg _ _ _

theorem pair_upper (v w : V) (b : s.Core) :
    m.pairValue v w b ≤ ∑ o, if visits b.sites v o then m.weights b o else 0 := by
  refine sum_le_sum fun o _ => ?_
  unfold pairTest
  by_cases hh : visits b.sites v o
  · rw [ite_eq_left hh,show b.hit v o = 1 from ite_eq_left hh,one_mul]
    exact mul_le_of_le_one_right (m.nonnegative _ _) (b.hit_unit _ _).2
  rw [ite_eq_right hh,show b.hit v o = 0 from ite_eq_right hh,zero_mul,mul_zero]

include he in
theorem per_turn (v w : V) (q : Turn V) : m.forTurn v w q ≤ 36*cutoff s.size d := by
  unfold forTurn
  split
  · unfold cutoff; positivity
  next z hz =>
    have hl : cutoff s.size D₂ ≤ cutoff s.size d :=
      inv_anti₀ (by have := G.scales.one; positivity : 0 < (s.size:ℝ)^d)
        (pow_le_pow_right₀ G.scales.one he.limits.2.1)
    have hn : (Fintype.card (s.Row v d z):ℝ) ≤ 18 := by exact_mod_cast s.rows v d z
    have hh (i : s.Row v d z) : m.pairValue v w (s.atRow v d z i) ≤ 2*cutoff s.size d := by
      have hb := m.individual he (G.saved _ _ q z hz) i.val
      have h₁ : (s.atRow v d z i).sites.site v < cutoff s.size d := i.property
      exact (m.pair_upper v w _).trans ((hb.site v).trans
        (mul_le_mul_of_nonneg_left (max_le h₁.le hl) (by norm_num)))
    refine (sum_le_sum (fun i _ => hh i)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact (mul_le_mul_of_nonneg_right hn (by unfold cutoff; positivity :
      0 ≤ 2*cutoff s.size d)).trans_eq (by ring)

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
