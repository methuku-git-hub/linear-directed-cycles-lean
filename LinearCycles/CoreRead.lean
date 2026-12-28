module

public import LinearCycles.VisitRecursion

/-! Counts on the entire core can be read on a shorter extension up to the index of the current charge. After a suffix is exposed, transport the entire calculation to its new starting vertex. -/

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

def coreHits (ht : VertexTransitive X) (e : V) (i j : ℕ) (f : V → ℝ) (dir : Bool)
    (o : CutWord X p R c) :=
  let x := List.ofFn o.2
  readHits ht e f dir (frame ht e (x.take i)) (part x i (R-j))

def coreCharge (ht : VertexTransitive X) (e : V) (i j : ℕ) (M : ℝ) (D : ℕ)
    (f : V → ℝ) (dir : Bool) (m : ℕ) (o : CutWord X p R c) :=
  Encounters.charge M D (coreHits ht e i j f dir o) m

def coreScale (p : Plan) (l m : ℕ) := exp (p.score l - p.score (l-m) + curved m/100)

def taxWeight (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (x : List (Letters X p)) :=
  exp (-(model ht e p w).tax x)

theorem coreScale_zero (p : Plan) (l : ℕ) : coreScale p l 0 = 1 := by
  simp [coreScale,curved,Real.zero_rpow (by norm_num : (9:ℝ)/10 ≠ 0)]

variable (ht : VertexTransitive X) (e : V) (M : ℝ) (D : ℕ) (f : V → ℝ)
    (hl : i+j+m ≤ R) (o : CutWord X p R c)
include hl

omit [Fintype V] in
theorem core_left_read :
    coreCharge ht e i j M D f true m o =
      hitCharge ht e p M D f true m (frame ht e ((List.ofFn o.2).take i)) (addLeft i m o) := by
  have hx : (part (List.ofFn o.2) i (i+m)).length = m := by
    rw [part_length _ _ (by rw [List.length_ofFn]; omega),Nat.add_sub_cancel_left]
  unfold coreCharge coreHits addLeft readLeft
  dsimp only
  rw [← pieces_join (List.ofFn o.2) (by omega : i ≤ i+m) (by omega : i+m ≤ R-j)]
  exact charge_prefix ht e M D f _ hx.ge _

omit [Fintype V] in
theorem core_right_read :
    coreCharge ht e i j M D f false m o =
      hitCharge ht e p M D f false m (shift ht e (rightBase ht e j m o)) (addRight ht e j m o) := by
  let l := List.ofFn o.2
  let b := R-(j+m)
  have hn : i ≤ b := by unfold b; omega
  have hm : b ≤ R-j := by unfold b; omega
  have hy : (part l b (R-j)).length = m := by
    rw [part_length _ _ (by simp [l])]
    unfold b; omega
  have hb : rightBase ht e j m o = frame ht e (l.take b) • e := by
    simp only [rightBase,cutExterior,exterior,outsideData,List.length_ofFn,cut_prefix _ (Nat.zero_le _)]
    rfl
  have ha : addRight ht e j m o = readFrom ht e (frame ht e (l.take b)) (part l b (R-j)) := by
    rw [addRight,readRight,List.length_ofFn]
  rw [hb,ha,charge_covariant]
  change hitCharge ht e p M D f false m (frame ht e (l.take i)) (part l i (R-j)) = _
  rw [← pieces_join l hn hm,charge_suffix ht e M D f _ _ hy.ge,← frame_append,cut_prefix _ hn]

end LinearCycles.Pieces
end
