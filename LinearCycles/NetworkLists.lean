module

public import LinearCycles.FurtherDeletion
public import LinearCycles.ListHeight
public import LinearCycles.RowLocation
public import LinearCycles.PointGroup

/-! Recover the counted cover of the chosen network at the larger counting exponent, using the same centers and transition data as in the recorded sample. -/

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
open Law Region
variable (hc : Connected X) (hξ : 3*ξ ≤ τ^4)
  (hl : ListHeight γ γ₀ s.size n)

def decode := decoder s.kernel (exp ((s.size:ℝ)^γ)) (massScale γ₀ s.size) G.E G.Z G.T e

def slots (s : Selection ht e α ε C B u) := (around X (3*s.size^4) e).card

include G in
theorem volume_estimate (v : V) :
    ((around X (100*s.size^4) v).card:ℝ) ≤ exp (height s.size) := by
  exact (G.diffuse.ball_size ht v _ le_rfl).trans
    (exp_le_exp.mpr (pow_le_pow_right₀ G.scales.one (by decide : 7 ≤ 15)))

include G hξ in
theorem missing : 2*ξ + 16*τ^3 ≤ 1/10^5 := by
  have hh := G.frame.hp
  have hu := G.frame.small
  linarith [pow_le_pow_left₀ hh.le hu 3,pow_le_pow_left₀ hh.le hu 4]

include hl hξ

include hc in
theorem weighted : LinearCycles.Network X (s.size^4) τ (massScale γ₀ s.size) G.Z G.weight :=
  network hc ht G.frame.c G.frame.pr G.frame.st G.frame.hb G.frame.hp G.frame.small
    G.diffuse.smooth G.frame.span hl.mass G.diffuse.middle (G.missing hξ) e

theorem cover :
    Counted X (s.size^4) (massScale γ₀ s.size) (height s.size) G.Z G.weight (slots s) G.decode :=
  counted ht G.frame.c G.frame.pr G.frame.st G.frame.hb G.frame.hp G.frame.small
    G.diffuse.positive G.frame.span e (reps_mass ht G.frame.pr G.frame.st G.diffuse.positive
      G.diffuse.middle (G.missing hξ)) G.diffuse.smooth (by linarith [hl.big])
      hl.coverage (G.volume_estimate e) hl.mass

end Network
end Selection

end LinearCycles.Pieces
end
