module

public import LinearCycles.CompareGuess

/-! Count guesses after comparison on fixed word lengths. The tilted score of the free block cancels against its tax-weighted endpoint estimate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}

variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}
variable {K₁ K₂ : Kernel V} {q₀ : ℕ} {o v₀ y₀ : V}

def freeHit (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (K : Kernel V) (n : ℕ) (U : V → Finset V) (g : Aut X) (d : ℝ)
    (x r y z : List (Letters X p)) :=
  compareHit ht e (tailKernel ht e p w n) K U (g • e) (g • endpoint ht e x)
    (g * frame ht e (x++r)) (exp (p.score x.length - d - (model ht e p w).tax x)) y z

theorem Selected.count_free (s : Selected ht e p α ε H C u L b w R)
    (hl : 0 < l) (hl' : l < R) (hm : m < R) (hk : k < R) (hK : Stochastic X K)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (g : Aut X) (c : ℝ) (n : ℕ) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m fun r =>
      D.keptAvg n fun y => D.keptAvg k (freeHit ht e p w K n U g c x r y)) ≤
      2*exp (-c)*d := by
  let D := model ht e p w
  let Q := conv K (tailKernel ht e p w k)
  let F := backList Q U (g • e)
  have hQ := conv_stochastic hK (s.tail_st hk)
  have hF := s.taxed_test hl hl' g F (back_nn hQ U _)
  have hs : ∑ v, F v ≤ d := back_cap hQ hu _
  have hp : 0 < exp (p.score l - c) := exp_pos _
  dsimp only
  refine le_trans (b := D.keptAvg l (fun x => exp (p.score l-c) *
    (exp (-D.tax x) * F (g • endpoint ht e x)))) (D.kept_mono ?_) ?_
  · intro x hx
    refine D.kept_le (s.advance.1 m hm).1 fun r _ => ?_
    unfold freeHit
    rw [hx]
    refine (s.compare_two hk hK (exp_pos _).le U _ _ _ n).trans_eq ?_
    rw [sub_eq_add_neg (p.score l-c),exp_add,mul_assoc]
  rw [D.kept_scale]
  refine (mul_le_mul_of_nonneg_left hF hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 2*exp (-p.score l))) hp.le).trans_eq ?_
  rw [← mul_assoc,mul_left_comm,← exp_add,show p.score l-c + -p.score l = -c by ring]

theorem freeHit_nn (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (K : Kernel V) (n : ℕ) (U : V → Finset V) (g : Aut X) (d : ℝ)
    (x r y z : List (Letters X p)) : 0 ≤ freeHit ht e p w K n U g d x r y z := by
  unfold freeHit compareHit
  split
  · exact inList_nn _ _ _
  exact le_rfl

end LinearCycles.Pieces
end
