module

public import LinearCycles.RotatedComparison
public import LinearCycles.PredictionMass

/-! The suffix penalty and tilted weight are unchanged by rotating the first letter after the cut, provided that the rotation fixes the root. -/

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
variable {g : Aut X} {y : List (Letters X p)}

omit [Fintype V] in
theorem turn_drop {s : Equiv.Perm (Letters X p)} (he : x.drop (i+1) = turn s (y.drop (i+1))) :
    x.drop (i+1+1) = y.drop (i+1+1) := by
  conv_lhs => rw [← List.drop_drop,he]
  conv_rhs => rw [← List.drop_drop]
  cases (y.drop (i+1)) <;> rfl

omit [Fintype V] in
theorem turn_after {s : Equiv.Perm (Letters X p)} (he : x.drop (i+1) = turn s (y.drop (i+1)))
    (k : ℕ) : part x (i+1) k = turn s (part y (i+1) k) := by
  simp only [part,List.drop_take,he]
  cases (y.drop (i+1)) <;> cases (k-(i+1)) <;> rfl

theorem future_eq (hg : g • e = e) (he : x.drop (i+1) = turn (rotate g) (y.drop (i+1)))
    (hi : i ≤ j) :
    tiltedWord ht e p R a w x j = tiltedWord ht e p R a w y j := by
  rcases hi.eq_or_lt with rfl|hh
  · have hv := preserved ht e p w g hg
    simp only [tiltedWord,tilt,deviation,turn_after he,hv.tax,hv.last,saved,hv.entry]
  exact word_right.after (turn_drop he) hh

theorem future_weight (hg : g • e = e) (hi : i ≤ a.left)
    (he : x.drop (i+1) = turn (rotate g) (y.drop (i+1))) :
    W (tiltedWord ht e p R a w) a.left a.depth i x =
      W (tiltedWord ht e p R a w) a.left a.depth i y := by
  have he' (j : ℕ) (hj : i ≤ j) :
      tiltedWord ht e p R a w x j = tiltedWord ht e p R a w y j := future_eq hg he hj
  unfold W Cuts.weight
  have hs : suffixMin (tiltedWord ht e p R a w x) a.left i =
      suffixMin (tiltedWord ht e p R a w y) a.left i := by
    rw [suffixMin,suffixMin,dite_eq_left hi,dite_eq_left hi]
    exact inf'_congr _ rfl fun j hj => he' _ (mem_Icc.mp hj).1
  rw [he' _ le_rfl,hs]

end LinearCycles.Pieces
end
