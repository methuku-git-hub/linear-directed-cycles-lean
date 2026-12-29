module

public import LinearCycles.SeedRange
public import LinearCycles.AdaptiveTests

/-! After fixing the seeds every candidate record has at most eighteen constituent indices. A union bound over the table suffices for any uniform collection of local tests on the arc coordinates. -/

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
variable {s}
namespace Network
variable (G : s.Network γ γ₀ τ ξ)
  {Idx : s.turn.Ω → Type} [∀ z, Fintype (Idx z)] {m : ℕ}
  (P : ∀ z : s.turn.Ω, Idx z → Draw X s.turn.Ω → Prop)

def byTable (v : V) (P : ∀ z : s.turn.Ω, Idx z → Draw X s.turn.Ω → Prop)
    (x : Draw X s.turn.Ω) := ∀ z ∈ s.tableAt v x, ∀ i, P z i x

variable (hi : ∀ z, Fintype.card (Idx z) ≤ 18)
    (hp : ∀ z i, Reliable G.law (s.arcCoords v) (Guards.allowance s.size m) (P z i))

include hi hp

theorem row_tests (z : s.turn.Ω) :
    Reliable G.law (s.arcCoords v) (Guards.allowance s.size (m+1))
      (fun x => ∀ i, P z i x) := by
  have hh : ((univ : Finset (Idx z)).card:ℝ) ≤ exp ((s.size:ℝ)^15) := by
    rw [card_univ]
    have h₁ : (Fintype.card (Idx z):ℝ) ≤ 18 := by exact_mod_cast hi z
    have h₂ : (18:ℝ) ≤ s.size := by exact_mod_cast (by have := G.scales.large; omega : 18 ≤ s.size)
    exact (h₁.trans (h₂.trans (le_self_pow₀ G.scales.one (by decide : 15 ≠ 0)))).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  exact (Reliable.many univ (P z) (fun i _ => hp z i) hh (budget_step s.size m).le).congr
    (fun _ _ => by simp)

theorem table_tests :
    Reliable G.law (s.nearCoords v) (Guards.allowance s.size (m+2)) (byTable v P) := by
  let Q := fun x y => ∀ z ∈ s.tableAt v x, ∀ i, P z i y
  refine Reliable.adaptive G.law Q (fun x _ => ?_) ?_ (s.apart_coords v)
    (filter_subset _ _) (filter_subset _ _)
  · exact Reliable.many _ (fun z y => ∀ i, P z i y) (fun z _ => G.row_tests P hi hp z)
      (G.table_bound v x) (budget_step s.size (m+1)).le
  intro x y _ _ he
  dsimp only [Q]
  rw [same_table he]


end Network
end Selection

end LinearCycles.Pieces
end
