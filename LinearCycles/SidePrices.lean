module

public import LinearCycles.CrossList
public import LinearCycles.RetainedEnds

/-! Two-constituent information costs for a suffix and a prefix at a single join, in the two possible orders. -/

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

def sidePrice (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (b : Bool) (x y : List (Letters X p)) :=
  let D := model ht e p w
  D.price (if b then x else y) * D.guessRow (x.length+y.length) (endpoint ht e (x++y))

theorem side_nn (b : Bool) (x y : List (Letters X p)) :
    0 ≤ sidePrice ht e p w b x y := mul_nonneg (Model.price_nn _ _) (guess_nn _ _ _)

theorem Selected.side_price (s : Selected ht e p α ε H C u L b w R)
    (hl : 0 < l) (hl' : l < R) (hm : 0 < m) (hm' : m < R) (b₀ : Bool) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m (sidePrice ht e p w b₀ x)) ≤ 2 := by
  let D := model ht e p w
  cases b₀ with
  | false =>
    refine D.kept_le (s.advance.1 _ hl').1 fun x hx => ?_
    refine le_trans (D.kept_mono ?_) (s.post_price hm hm' (frame ht e x) (l+m))
    intro y hy
    simp only [sidePrice,hx,hy,endpoint_append,Bool.false_eq_true,ite_false,le_refl]
  | true =>
    refine le_trans (D.kept_mono ?_) (s.pre_price hl hl' hm' (l+m))
    intro x hx
    refine D.kept_mono fun y hy => ?_
    simp only [sidePrice,hx,hy,ite_true,le_refl]

theorem Selected.side_cut (s : Selected ht e p α ε H C u L b w R)
    (hl : i < l) (hl' : l < R) (hm : j < m) (hm' : m < R) (b₀ : Bool) :
    let D := model ht e p w
    D.keptAvg l (fun x => D.keptAvg m fun y =>
      sidePrice ht e p w b₀ (x.drop i) (y.take (j+1))) ≤ 8 := by
  let D := model ht e p w
  let G := sidePrice ht e p w b₀
  have hh := s.side_price (by omega : 0 < l-i) (by omega) (Nat.succ_pos j) (by omega) b₀
  have hn (x y) : 0 ≤ G x y := side_nn _ _ _
  refine le_trans (D.kept_drop s.advance.1 s.plan.bounds.small hl' hl.le
    (F := fun x => D.keptAvg m fun y => G x (y.take (j+1)))
    (fun x => D.kept_nn m fun y => hn _ _)) ?_
  refine le_trans (b := 2*(2*(D.keptAvg (l-i) fun x => D.keptAvg (j+1) (G x))))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · rw [← D.kept_scale]
    exact D.kept_mono fun x _ => D.kept_take s.advance.1 s.plan.bounds.small hm' hm (hn x)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)

end LinearCycles.Pieces
end
