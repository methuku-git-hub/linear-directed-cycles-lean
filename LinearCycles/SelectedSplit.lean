module

public import LinearCycles.ExteriorSplit
public import LinearCycles.SegmentAtom

/-! Splitting the terminal law before and after the hidden interval costs a polynomial factor. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.three_bound (h : i+k+j = R) (hi : 0 < i) (hk : 0 < k)
    {F : List (Letters X p) → ℝ} (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p w
    (D.terminalLaw R).mean (fun z => F (List.ofFn z)) ≤
      8*(R:ℝ)^C * (D.keptAvg i fun x => D.keptAvg k fun y => D.keptAvg j (fun z => F (x++y++z))) := by
  let D := model ht e p w
  let B := D.keptAvg i fun x => D.keptAvg k fun y => D.keptAvg j (fun z => F (x++y++z))
  have hn : 0 ≤ B := D.kept_nn _ fun _ => D.kept_nn _ fun _ => D.kept_nn _ fun _ => hf _
  have ht' := D.terminal_product hi (show i < i+k by omega) (show i+k ≤ R by omega)
    s.advance.1 s.plan.bounds.small s.advance.2.2
  rw [Nat.add_sub_cancel_left,show R-(i+k)=j by omega] at ht'
  have he : D.sigma i * D.sigma k * D.sigma j ≤ 8*(R:ℝ)^C * D.removed R := by
    linarith [s.terminal_cost]
  apply le_of_mul_le_mul_right _ s.removed
  exact (D.split_terminal h hi hk s.removed (s.advance.1 i (by omega)).1
    (s.advance.1 k (by omega)).1 (s.advance.1 j (by omega)).1 hf).trans
    ((mul_le_mul_of_nonneg_left he hn).trans_eq (by change B * _ = _ * B * _; ring))

end LinearCycles.Pieces
end
