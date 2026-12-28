module

public import LinearCycles.SidePrices

/-! Count all positive-length suffix and prefix choices, including equality at the two exterior boundaries. -/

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

def sideSum (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (b : Bool) (x y : List (Letters X p)) :=
  ∑ i ∈ Finset.range x.length, ∑ j ∈ Finset.range y.length,
    sidePrice ht e p w b (x.drop i) (y.take (j+1))

theorem sideSum_nn (b : Bool) (x y : List (Letters X p)) :
    0 ≤ sideSum ht e p w b x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => side_nn _ _ _

theorem side_le (hi : i < x.length) (hj : j < y.length) (b : Bool) :
    sidePrice ht e p w b (x.drop i) (y.take (j+1)) ≤ sideSum ht e p w b x y := by
  let F := fun i j => sidePrice ht e p w b (x.drop i) (y.take (j+1))
  have hn (i j) : 0 ≤ F i j := side_nn _ _ _
  exact le_trans (single_le_sum (f := F i) (fun _ _ => hn i _) (mem_range.mpr hj))
    (single_le_sum (f := fun i => ∑ j ∈ Finset.range y.length, F i j)
      (fun _ _ => sum_nonneg fun _ _ => hn _ _) (mem_range.mpr hi))

theorem Selected.side_sum (s : Selected ht e p α ε H C u L b w R)
    (hl : l < R) (hm : m < R) (b₀ : Bool) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m (sideSum ht e p w b₀ x)) ≤ (R:ℝ)^2*8 := by
  let D := model ht e p w
  let F := fun i j (x y : List (Letters X p)) => sidePrice ht e p w b₀ (x.drop i) (y.take (j+1))
  have he : D.keptAvg l (fun x => D.keptAvg m (sideSum ht e p w b₀ x)) =
      D.keptAvg l (fun x => D.keptAvg m fun y => ∑ i ∈ Finset.range l,
        ∑ j ∈ Finset.range m, F i j x y) := by
    refine D.kept_congr fun x hx => D.kept_congr fun y hy => ?_
    rw [sideSum,hx,hy]
  refine he.trans_le ?_
  simp only [kept_sum_right]
  refine le_trans (b := ∑ _i ∈ Finset.range l, ∑ _j ∈ Finset.range m, (8:ℝ))
    (sum_le_sum fun i hi => sum_le_sum fun j hj =>
      s.side_cut (mem_range.mp hi) hl (mem_range.mp hj) hm b₀) ?_
  rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,sq,← mul_assoc]
  gcongr

end LinearCycles.Pieces
end
