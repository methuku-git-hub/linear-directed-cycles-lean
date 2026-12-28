module

public import LinearCycles.EarlyCut

/-! Average the random split under the original tilted law and the independent intervening distribution. -/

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
open Tests
variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}

def bill (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (R : ℕ) (a : Window) (j : Fin (a.right+1)) (g : Aut X)
    (P : Law T) (G : T → List (Letters X p))
    (F : ℕ → List (Letters X p) → List (Letters X p) → ℝ) :=
  (cutLaw ht e p R a w).mean (fun z => P.mean fun r => F z.1.val (G r) (rotated g j z))

theorem bill_add (F F' : ℕ → List (Letters X p) → List (Letters X p) → ℝ) :
    bill ht e p w R a j₀ g P G (fun i r y => F i r y + F' i r y) =
      bill ht e p w R a j₀ g P G F + bill ht e p w R a j₀ g P G F' := by
  simp only [bill,Law.plus]

theorem Covers.mean (h : Covers ht e U t A₀ B₀) (hA : ∀ i x r y, 0 ≤ A₀ i x r y)
    (hb : (model ht e p w).Before ε S) (he : ε ≤ 1/2) (hn : n < S)
    (hi : a.left+1 ≤ n) (hr : ∀ r, (G r).length ≤ t)
    (h₁ : (cutLaw ht e p R a w).mean (fun z => earlyCut t z.1.val) ≤ c)
    (h₂ : bill ht e p w R a j₀ g P G (freeMean (model ht e p w) A₀) ≤ f)
    (h₃ : bill ht e p w R a j₀ g P G (fun i r y =>
      paidMean ht e (model ht e p w) n t h₀ B₀ i r.length r y) ≤ f') :
    (cutLaw ht e p R a w).mean (fun z => P.mean (fun r =>
      (model ht e p w).keptAvg n (fun x => hitList ht e h₀ U x (G r ++ rotated g j₀ z)))) ≤
        c + 2*(f+f') := by
  let W := cutLaw ht e p R a w
  refine le_trans (W.mono fun z => P.mono fun r =>
    h.fill hA hb he hn (show z.1.val+1 ≤ n from z.1.isLt.trans_le hi)
      (hr r) (rotated g j₀ z) h₀) ?_
  simp only [Law.plus,Law.mean_const,Law.scale]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by norm_num))

theorem free_add (D : Model (Letters X p) V) (A A' : Charge X p) (i : ℕ)
    (r y : List (Letters X p)) :
    freeMean D (fun i x r y => A i x r y + A' i x r y) i r y =
      freeMean D A i r y + freeMean D A' i r y := by
  unfold freeMean
  split
  · exact D.kept_plus _ _ _
  simp

theorem paid_add (ht : VertexTransitive X) (e : V) (D : Model (Letters X p) V)
    (n t : ℕ) (g : Aut X) (B B' : GuessCost X p) (i m : ℕ)
    (r y : List (Letters X p)) :
    paidMean ht e D n t g (fun h i x r y => B h i x r y + B' h i x r y) i m r y =
      paidMean ht e D n t g B i m r y + paidMean ht e D n t g B' i m r y := by
  unfold paidMean
  split
  · simp only [kept_plus]
  simp

end LinearCycles.Pieces
end
