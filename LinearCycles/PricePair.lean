module

public import LinearCycles.PriceTest
public import LinearCycles.CompareGuess

/-! For information tests crossing both joins, the two endpoint prices pay for the list. The provisional kernel stays rooted at the left endpoint of the tested interval. -/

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
variable {J : p.sizes} {z' : List (Letters X p)}

def weightedBack (P : V → ℝ) (K : Kernel V) (g : Aut X) (U : V → Finset V) (v : V) :=
  ∑ z, P z * backList K U (g • z) v

theorem weighted_cap (e : V) (hK : Stochastic X K) (g : Aut X)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (n : ℕ) :
    ∑ v, weightedBack (D.guessRow n) K g U v ≤ d := by
  unfold weightedBack
  rw [sum_comm]
  refine le_trans (b := ∑ z, D.guessRow n z * d) (sum_le_sum fun z _ => ?_) ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (back_cap hK hu _) (D.guess_nn n _)
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left ((Nat.cast_nonneg _).trans (hu e)) (D.guess_sum _)

def pricePair (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (U : V → Finset V) (g : Aut X) (x r y z : List (Letters X p)) :=
  let D := model ht e p w
  D.price x * (D.price y * (D.guessRow n (endpoint ht e ((x++r)++y)) *
    hitList ht e g U x (r++(y++z))))

theorem pair_price_nn (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (U : V → Finset V) (g : Aut X) (x r y z : List (Letters X p)) :
    0 ≤ pricePair ht e p w n U g x r y z :=
  mul_nonneg (Model.price_nn _ _) (mul_nonneg (Model.price_nn _ _)
    (mul_nonneg (guess_nn _ _ _) (inList_nn _ _ _)))

theorem pair_last (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n k : ℕ) (U : V → Finset V) (g : Aut X) (x r y : List (Letters X p)) :
    let D := model ht e p w
    let z := endpoint ht e ((x++r)++y)
    D.keptAvg k (pricePair ht e p w n U g x r y) =
      D.price x * (D.price y * (D.guessRow n z *
        backList (tailKernel ht e p w k) U (g • z) (g • endpoint ht e x))) := by
  let D := model ht e p w
  unfold pricePair
  dsimp only
  rw [D.kept_scale,D.kept_scale,D.kept_scale]
  refine congrArg (D.price x * ·) (congrArg (D.price y * ·)
    (congrArg (D.guessRow n (endpoint ht e ((x++r)++y)) * ·) ?_))
  simpa only [hitList,backList,endpoint,frame_append,mul_smul] using
    kept_endpoint ht e p w (g * frame ht e ((x++r)++y)) k (inList U (g • endpoint ht e x))

end LinearCycles.Pieces
end
