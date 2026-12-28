module

public import LinearCycles.InfoSum
public import LinearCycles.SeamParts

/-! Internal tax at a concatenation includes the last tag of the left word whenever both sides are nonempty. -/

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

omit [Fintype A] in
theorem tax_append (f : A → ℕ) {x y : List A} (hx : 0 < x.length) (hy : 0 < y.length) :
    taxSum f (x++y) = taxSum f x + atTag f (x++y) (x.length-1) + taxSum f y := by
  have hh := tax_seam (x := x++y) f hx
    (by simp; omega : x.length < (x++y).length) le_rfl
  simpa only [part,List.take_length,List.take_left,List.drop_zero,List.drop_left] using hh.symm

omit [Fintype A] in
theorem tax_both (f : A → ℕ) (x y : List A) :
    taxSum f x + taxSum f y ≤ taxSum f (x++y) := by
  have hh := tax_two (x := x++y) f (Nat.zero_le x.length) le_rfl
    (by simp : x.length ≤ (x++y).length) le_rfl
  simpa only [part,List.take_length,List.take_left,List.drop_zero,List.drop_left] using hh

omit [Fintype V] in
theorem tag_last (J : p.sizes) (hx : 0 < x.length) (y : List (Letters X p)) :
    atTag (mark (p := p)) (setTag (some J) x ++ y) (x.length-1) = J.val := by
  induction x using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton x a _ =>
    rcases a with ⟨b,u⟩
    rw [atTag,setTag_end,List.length_append,List.length_singleton,Nat.add_sub_cancel,part,
      List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),List.drop_left]
    rfl

theorem tagged_tax (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) {x y : List (Letters X p)} (hx : 0 < x.length) (hy : 0 < y.length) :
    let D := model ht e p w
    D.tax (setTag (some J) x ++ y) = D.tax x + J.val + D.tax y := by
  let f := mark (X := X) (p := p)
  have hh := tax_append f (x := setTag (some J) x) (by simpa using hx) hy
  rw [setTag_length,tag_last J hx,(free_tax f).set] at hh
  exact hh

omit [Fintype A] [Fintype T] in
theorem take_setTag {x : List (A × T)} (t : T) (hi : i < x.length) :
    (setTag t x).take i = x.take i := by
  induction x using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton x a _ =>
    rcases a with ⟨b,u⟩
    simp only [List.length_append,List.length_singleton] at hi
    rw [setTag_end,List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

end LinearCycles.Pieces
end
