module

public import LinearCycles.SeamWitness

/-! Charge the list event at a failed crossing of both joins to the corresponding pair of exterior positions, including a zero middle length. -/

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

theorem both_paid (s : Selected ht e p α ε H C u L b w R)
    (hi : i < x.length) (hj : j < y.length)
    (hf : OnlyInfo (model ht e p w) (joinedWord J (x.drop i) r' ++ y.take (j+1)))
    (g : Aut X) (U : V → Finset V) :
    hitList ht e g U x (r'++y) ≤ seamSaving J.val r'.length *
      bothSum ht e p w U g x r' y := by
  let D := model ht e p w
  have hh := s.both_witness (by rw [List.length_drop]; omega : 0 < (x.drop i).length)
    (by rw [List.length_take]; omega : 0 < (y.take (j+1)).length) hf
  dsimp only at hh
  rw [List.length_drop,List.length_take,min_eq_left hj] at hh
  have hn : 0 ≤ hitList ht e g U x (r'++y) := inList_nn _ _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (both_le (ht := ht) (w := w)
      (U := U) (g := g) hi hj r') (exp_pos _).le)
  refine (le_mul_of_one_le_left hn hh).trans_eq ?_
  unfold bothCuts pricePair
  dsimp only
  rw [← hit_append,List.take_append_drop,List.take_append_drop]
  ring

omit [Fintype V] in
theorem hit_le_one (ht : VertexTransitive X) (e : V) (g : Aut X) (U : V → Finset V)
    (x y : List (Letters X p)) : hitList ht e g U x y ≤ 1 := by
  unfold hitList inList
  split <;> norm_num

end LinearCycles.Pieces
end
