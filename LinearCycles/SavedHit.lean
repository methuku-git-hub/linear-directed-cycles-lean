module

public import LinearCycles.PredecessorSum
public import LinearCycles.PriorKernel

/-! Translate a comparison between saved endpoint masses into the list event for the actual frame before the split. -/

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

theorem saved_hit (hg : (model ht e p w).saved n (endpoint ht e y) ≤
    exp (p.score x.length-c-(model ht e p w).tax x) *
      (model ht e p w).saved l (endpoint ht e ((x++r')++y)))
    (U : V → Finset V) (g : Aut X) (z : List (Letters X p)) :
    freeHit ht e p w (tailKernel ht e p w l) n U g c x r' y z =
      hitList ht e g U x (r'++(y++z)) := by
  let D := model ht e p w
  let H := g * frame ht e (x++r')
  have hh : compares (tailKernel ht e p w n) (tailKernel ht e p w l)
      (g • e) (H • e) (H • endpoint ht e y) (exp (p.score x.length-c-D.tax x)) := by
    have he : H • endpoint ht e y = g • endpoint ht e ((x++r')++y) := by
      rw [endpoint_append,mul_smul]
    unfold compares tailKernel
    rw [D.saved_at ht (framed ht e p w),he,D.saved_at ht (framed ht e p w)]
    exact hg
  rw [freeHit,compareHit,ite_eq_left hh]
  simp only [hitList,endpoint,frame_append,mul_smul]

theorem split_hit (hg : (model ht e p w).saved n (endpoint ht e (y.take n)) ≤
    exp (p.score (x.drop j).length-c-(model ht e p w).tax (x.drop j)) *
      (model ht e p w).saved l (endpoint ht e ((x.drop j ++ r')++ y.take n)))
    (U : V → Finset V) (g : Aut X) :
    splitHit ht e p w (tailKernel ht e p w l) j n U g c x r' y =
      hitList ht e g U x (r'++y) := by
  rw [splitHit,saved_hit hg,← hit_append,List.take_append_drop,List.take_append_drop]

end LinearCycles.Pieces
end
