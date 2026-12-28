module

public import LinearCycles.CorePoint

/-! A uniform price for one new encounter. Sum first over target vertices and then over the slots in the new piece. -/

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
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}

def insideSet (S : Finset V) (v : V) := ∑ b ∈ S, atVertex b v

omit [Fintype V] in
theorem insideSet_eq (S : Finset V) (v : V) : insideSet S v = if v ∈ S then 1 else 0 := by
  simp [insideSet,atVertex]

omit [Fintype V] in
theorem insideSet_nn (S : Finset V) (v : V) : 0 ≤ insideSet S v := by
  rw [insideSet_eq]; split <;> norm_num

omit [Fintype V] in
theorem readHits_cap (ht : VertexTransitive X) (e : V) (S : Finset V) (dir : Bool) (g : Aut X)
    (x : List (Letters X p)) (i : ℕ) :
    readHits ht e (insideSet S) dir g x i ≤ ((p.radius+3:ℕ):ℝ) := by
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
  intro a _
  rw [insideSet_eq]; split <;> norm_num

def pointCost (r : ℕ) := 8*((r+3:ℕ):ℝ)^2 * exp 5
def gapPrefix (r : ℕ) (δ B : ℝ) := ((r+3:ℕ):ℝ) * (pointCost r * shellFactor δ B)
def gapCost (r : ℕ) (δ B : ℝ) (j : ℕ) := gapPrefix r δ B * decay δ j

theorem pointCost_pos (r : ℕ) : 0 < pointCost r := by unfold pointCost; positivity

theorem gapPrefix_nn (r : ℕ) (hd : 0 < δ) (hb : 0 ≤ B) : 0 ≤ gapPrefix r δ B :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pointCost_pos r).le (shellFactor_nn hd hb))

theorem gapCost_nn (r : ℕ) (hd : 0 < δ) (hb : 0 ≤ B) (j : ℕ) : 0 ≤ gapCost r δ B j :=
  mul_nonneg (gapPrefix_nn r hd hb) (decay_pos _ _).le

theorem edge_sum (hs : ShellCount W S B) (hw : Light W) (hd : 0 < δ) (hb : 0 ≤ B)
    (he : ∀ a : Fin (p.radius+3), ∀ y ∈ S, ∀ i : ℕ, best W v y ≤ exp (-(i:ℝ)) →
      c₀ * readPay ht e w τ dir j v (edgePoint ht e p dir a y) ≤
        pointCost p.radius * decay δ j * decay δ i) :
    c₀ * readPay ht e w τ dir j v (edgeHit ht e p (insideSet S) dir) ≤ gapCost p.radius δ B j := by
  let E := edgePoint ht e p dir
  let P : Fin (p.radius+3) → WordTest X p := fun a g x => ∑ y ∈ S, E a y g x
  change c₀ * readPay ht e w τ dir j v (fun g x => ∑ a, P a g x) ≤ _
  rw [readPay_sum _ _ _ _ _ _ _ univ P,Finset.mul_sum]
  have hh (a : Fin (p.radius+3)) :
      c₀ * readPay ht e w τ dir j v (P a) ≤ pointCost p.radius * decay δ j * shellFactor δ B := by
    unfold P
    rw [readPay_sum _ _ _ _ _ _ _ S (E a),Finset.mul_sum]
    exact hs.sum hw hd hb (mul_nonneg (pointCost_pos _).le (decay_pos _ _).le) v (he a)
  refine (sum_le_sum fun a _ => hh a).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold gapCost gapPrefix
  ring

theorem Selected.core_edge (s : Selected ht e p α ε H C u L b₀ w R)
    (hl : 2*k+1 ≤ l) (hk : k+1 < R) (dir : Bool) (v : V)
    (hs : ShellCount (walkMetric ht e p w) S B) (hb : 0 ≤ B) :
    expansion p l (k+1) * readPay ht e w (taxWeight ht e w) dir (k+1) v
      (edgeHit ht e p (insideSet S) dir) ≤ gapCost p.radius (1/400) B (k+1) :=
  edge_sum hs (walk_light ht e p w) (by norm_num) hb fun a _ _ _ h => s.core_point hl hk dir a h

end LinearCycles.Pieces
end
