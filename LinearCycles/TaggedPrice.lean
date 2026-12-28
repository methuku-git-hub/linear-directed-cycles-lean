module

public import LinearCycles.TagAppend
public import LinearCycles.ScoreChange

/-! Subadditivity of the score and the new internal tag give an exponential saving at a crossing information failure. -/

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

def OnlyInfo (D : Model (Letters X p) V) (x : List (Letters X p)) :=
  D.early x = 1 ∧ D.test x ≠ 1

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.tagged_price (hx : 0 < x.length) (hy : 0 < y.length)
    (hh : OnlyInfo (model ht e p w) (setTag (some J) x ++ y)) :
    let D := model ht e p w
    1 ≤ exp (1-(J.val:ℝ)) * (D.price x * D.price y) *
      D.guessRow (x.length+y.length) (endpoint ht e (x++y)) := by
  let D := model ht e p w
  have hu := D.price_failure hh.1 hh.2
  have he : D.last (setTag (some J) x ++ y) = endpoint ht e (x++y) := by
    change endpoint ht e _ = _
    rw [endpoint_append,endpoint_append,(free_frame ht e).set]
  have hh' := tagged_tax ht e p w J hx hy
  rw [List.length_append,setTag_length,he,hh'] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (D.guess_nn _ _))
  unfold Model.price
  rw [← exp_add,← exp_add,exp_le_exp]
  have hc : D.score = Pieces.score α := s.plan.score_eq
  rw [hc]
  linarith only [score_sub α x.length y.length]

theorem Selected.price_bound (hm : x.length ≤ m) :
    (model ht e p w).price x ≤ exp (2*(m:ℝ)) := by
  let D := model ht e p w
  have h : D.score x.length ≤ 2*(x.length:ℝ) := s.plan.bounds.upper _
  exact exp_le_exp.mpr ((sub_le_self _ ((s.ready s.valid).tax x)).trans (h.trans (by gcongr)))

theorem Selected.price_split (J : p.sizes) (x y : List (Letters X p)) :
    let D := model ht e p w
    D.price (setTag (some J) x ++ y) ≤ D.price x * D.price y := by
  let D := model ht e p w
  have hh : D.tax (setTag (some J) x) + D.tax y ≤ D.tax (setTag (some J) x ++ y) :=
    tax_both (mark (p := p)) _ _
  rw [join_tax ht e p w J x] at hh
  have hc : D.score = Pieces.score α := s.plan.score_eq
  change D.price _ ≤ D.price x * D.price y
  rw [Model.price,Model.price,Model.price,← exp_add,exp_le_exp,List.length_append,setTag_length,hc]
  linarith only [score_sub α x.length y.length,hh]

end LinearCycles.Pieces
end
