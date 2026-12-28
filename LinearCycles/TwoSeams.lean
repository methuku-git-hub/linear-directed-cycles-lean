module

public import LinearCycles.SetTagCost
public import LinearCycles.PastPrediction

/-! The cost for forcing both new tags is at most the square of the inverse tag mass. This holds also in the one-join case when the intervening word is empty. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model
variable {p : Plan} {ht : VertexTransitive X} {w : Edge X → ℝ} {a s : ℕ}
    {x y z : List (Letters X p)} {F : List (Letters X p) → ℝ}
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) (H : p.sizes)

def joinedWord {p : Plan} (H : p.sizes) (x z : List (Letters X p)) :=
  setTag (some H) x ++ setTag (some H) z

def joinCost (p : Plan) (H : p.sizes) := (H.val:ℝ)^p.power

theorem raw_seam_cost (hp : 0 < H.val) (n : ℕ) (F : List (Letters X p) → ℝ)
    (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p w
    avg D.law n (fun x => F (setTag (some H) x)) ≤ joinCost p H * avg D.law n F := by
  let D := model ht e p w
  have hh : 1/joinCost p H * avg D.law n (fun x => F (setTag (some H) x)) ≤ avg D.law n F :=
    set_tag_cost (tensor (pairLaw ht e p.radius w) (Tests.flat (Aut X))) p.tags (some H) n F hf
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by unfold joinCost; positivity),mul_comm] at hh
  exact hh

theorem two_seams (hp : 0 < H.val) (a s : ℕ) (F : List (Letters X p) → ℝ)
    (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p w
    avg D.law a (fun x => avg D.law s (fun z => F (joinedWord H x z))) ≤
      (joinCost p H)^2 * avg D.law (a+s) F := by
  let D := model ht e p w
  have hh := raw_seam_cost ht e p w H hp a
    (fun x => avg D.law s (fun z => F (x++setTag (some H) z)))
    (fun _ => avg_nonneg _ fun _ _ => hf _)
  refine le_trans hh ?_
  rw [sq,avg_append,mul_assoc,← avg_scale D.law a (joinCost p H)
    (fun x => avg D.law s (fun z => F (x++z)))]
  refine mul_le_mul_of_nonneg_left (avg_mono _ fun x _ => ?_) (by unfold joinCost; positivity)
  exact raw_seam_cost ht e p w H hp s (fun z => F (x++z)) (fun _ => hf _)

end LinearCycles.Pieces
end
