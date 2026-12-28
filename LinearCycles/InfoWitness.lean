module

public import LinearCycles.TaggedPrice

/-! Each failure with unchanged early tests is paid by its own term in the endpoint sums. The length of the short word absorbs the score of whichever part of it was used. -/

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

theorem saving_eq (J m : ℕ) :
    seamSaving J m = exp (1-(J:ℝ)) * exp (2*(m:ℝ)) := by
  rw [seamSaving,← exp_add]
  congr 1
  ring

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.side_witness (hx : 0 < x.length) (hy : 0 < y.length)
    (b₀ : Bool) (hm : (if b₀ then y else x).length ≤ m)
    (hh : OnlyInfo (model ht e p w) (setTag (some J) x ++ y)) :
    1 ≤ seamSaving J.val m * sidePrice ht e p w b₀ x y := by
  let D := model ht e p w
  have hu := s.tagged_price hx hy hh
  rw [saving_eq]
  have hv := s.price_bound hm
  have he : D.price x * D.price y ≤ exp (2*(m:ℝ)) * D.price (if b₀ then x else y) := by
    cases b₀ with
    | false => exact mul_le_mul_of_nonneg_right hv (D.price_nn _)
    | true =>
      rw [mul_comm (D.price x)]
      exact mul_le_mul_of_nonneg_right hv (D.price_nn _)
  exact hu.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (exp_pos _).le)
    (D.guess_nn _ _)).trans_eq (by unfold sidePrice; dsimp only; ring))

theorem Selected.both_witness (hx : 0 < x.length) (hy : 0 < y.length)
    (hh : OnlyInfo (model ht e p w) (joinedWord J x r' ++ y)) :
    let D := model ht e p w
    1 ≤ seamSaving J.val r'.length * (D.price x * (D.price y *
      D.guessRow (x.length+r'.length+y.length) (endpoint ht e ((x++r')++y)))) := by
  let D := model ht e p w
  rw [joinedWord,List.append_assoc] at hh
  have hu := s.tagged_price hx (by simp; omega : 0 < (setTag (some J) r' ++ y).length) hh
  have hv : D.price (setTag (some J) r' ++ y) ≤ exp (2*(r'.length:ℝ)) * D.price y :=
    (s.price_split J r' y).trans (mul_le_mul_of_nonneg_right (s.price_bound (x := r') le_rfl) (D.price_nn _))
  dsimp only at hu ⊢
  rw [List.length_append,setTag_length,← Nat.add_assoc,← List.append_assoc,
    endpoint_append ht e (x ++ setTag _ _),frame_append,(free_frame ht e).set,
    ← frame_append,← endpoint_append] at hu
  rw [saving_eq]
  refine hu.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (D.price_nn x)) (exp_pos _).le)
      (D.guess_nn _ _)).trans_eq ?_)
  ring

end LinearCycles.Pieces
end
