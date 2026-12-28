module

public import LinearCycles.TaxedTest

/-! Sum the suffix after the anchor, then use the kernel comparison on the interval ending at the anchor. The resulting bound is uniform in the incoming frame. -/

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

theorem back_conv (K Q : Kernel V) (U : V → Finset V) (o v : V) :
    backList (conv K Q) U o v = ∑ y, K o y * backList Q U y v := by
  simp only [backList,conv,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

def compares (A K : Kernel V) (o w y : V) (c : ℝ) := A w y ≤ c*K o y

theorem compare_sum (hK : Stochastic X K) (hQ : Stochastic X K₁)
    (A : Kernel V) (U : V → Finset V) (o w v : V) (hc : 0 ≤ c) :
    (∑ y, A w y * (if compares A K o w y c then backList K₁ U y v else 0)) ≤
       c * backList (conv K K₁) U o v := by
  rw [back_conv,Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  split
  next h => exact mul_le_mul_of_nonneg_right h (back_nn hQ _ _ _)
  rw [mul_zero]
  exact mul_nonneg (mul_nonneg hc (hK.nonneg _ _)) (back_nn hQ _ _ _)

def compareHit (ht : VertexTransitive X) (e : V) (A K : Kernel V)
    (U : V → Finset V) (o v : V) (g : Aut X) (c : ℝ) (y z : List (Letters X p)) :=
  if compares A K o (g • e) (g • endpoint ht e y) c
  then inList U v (g • endpoint ht e (y++z)) else 0

theorem compare_last (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (A K : Kernel V) (U : V → Finset V) (o v : V) (g : Aut X) (c : ℝ)
    (y : List (Letters X p)) (k : ℕ) :
    (model ht e p w).keptAvg k (compareHit ht e A K U o v g c y) =
      if compares A K o (g • e) (g • endpoint ht e y) c then
        backList (tailKernel ht e p w k) U (g • endpoint ht e y) v else 0 := by
  unfold compareHit
  split
  · simpa only [backList,endpoint,frame_append,← mul_smul,mul_assoc] using
      kept_endpoint ht e p w (g*frame ht e y) k (inList U v)
  exact kept_zero _ _

theorem Selected.compare_two (s : Selected ht e p α ε H C u L b w R) (hk : k < R)
    (hK : Stochastic X K) (hc : 0 ≤ c) (U : V → Finset V) (o v : V) (g : Aut X) (n : ℕ) :
    let D := model ht e p w
    D.keptAvg n (fun y => D.keptAvg k
      (compareHit (p := p) ht e (tailKernel ht e p w n) K U o v g c y)) ≤
      c * backList (conv K (tailKernel ht e p w k)) U o v := by
  let A := tailKernel ht e p w n
  let B := tailKernel ht e p w k
  let F := fun y => if compares A K o (g • e) y c then backList B U y v else 0
  simp only [compare_last]
  exact (kept_endpoint ht e p w g n F).trans_le (compare_sum hK (s.tail_st hk) A U o _ v hc)

end LinearCycles.Pieces
end
