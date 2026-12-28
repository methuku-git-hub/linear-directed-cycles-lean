module

public import LinearCycles.SplitGuess

/-! A union bound over predecessor positions in the free stretch, at fixed initial cut and intervening length. The resulting cost depends linearly on the maximum list size. -/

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

def onePrior (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (U : V → Finset V) (N : ℕ) (c : ℝ) (g : Aut X) (i j : ℕ) (x r y : List (Letters X p)) :=
  if j+1 < x.length then
    splitHit ht e p w (tailKernel ht e p w (N-(j+1))) (j+1) (N-(i+1)) U g c x r y
  else 0

def allPrior (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (U : V → Finset V) (N : ℕ) (c : ℝ) : GuessCost X p :=
  fun g i x r y => ∑ j ∈ Finset.range (i+1), onePrior ht e p w U N c g i j x r y

theorem onePrior_nn (g : Aut X) (i j : ℕ) (x r y : List (Letters X p)) :
    0 ≤ onePrior ht e p w U N c g i j x r y := by
  unfold onePrior splitHit
  split
  · exact freeHit_nn _ _ _ _ _ _ _ _ _ _ _ _ _
  exact le_rfl

theorem allPrior_nn (g : Aut X) (i : ℕ) (x r y : List (Letters X p)) :
    0 ≤ allPrior ht e p w U N c g i x r y := sum_nonneg fun _ _ => onePrior_nn _ _ _ _ _ _

variable (s : Selected ht e p α ε H C u L b w R)
    (hl : l < R) (hm : m < R) (hk : k < R) (hN : N ≤ R) (hn : N-(i+1) ≤ k)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d)
include s hl hm hk hN hn hu

theorem Selected.onePrior_bound (g : Aut X) (j : ℕ) (c : ℝ) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m fun r =>
      D.keptAvg k fun y => onePrior ht e p w U N c g i j x r y) ≤ 8*exp (-c)*d := by
  let D := model ht e p w
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans (hu e)
  dsimp only
  by_cases hj : j+1 < l
  · refine le_trans (D.kept_mono ?_) (s.split_guess hj hl hm hn hk
      (s.tail_st (by omega : N-(j+1) < R)) hu g c)
    intro x hx
    simp only [onePrior,hx,ite_eq_left hj,le_refl]
  refine le_trans (D.kept_le (s.advance.1 l hl).1 (c := 0) ?_) (by positivity)
  intro x hx
  simp only [onePrior,hx,ite_eq_right hj,kept_zero,le_refl]

theorem Selected.allPrior_bound (g : Aut X) (c : ℝ) :
    triple (model ht e p w) l m k (allPrior ht e p w U N c g) i ≤
      ((i+1:ℕ):ℝ)*(8*exp (-c)*d) := by
  simp only [triple,allPrior,kept_sum_right]
  have hh := sum_le_sum (s := Finset.range (i+1))
    fun j _ => s.onePrior_bound hl hm hk hN hn hu g j c
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  exact hh

end LinearCycles.Pieces
end
