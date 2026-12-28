module

public import LinearCycles.PairTriangle
public import LinearCycles.StationaryCut

/-! Sum the estimates for the two orders of the positions. Equality of positions is allowed and can be counted in both triangular bounds. -/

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
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}
open Tests
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}

theorem orbit_swap (X : Digraph V) (x y v z : V) :
    orbitPair X x y v z = orbitPair X y x z v := by
  rw [orbit_product,orbit_product]
  exact congrArg ((Fintype.card V:ℝ) * ·) (Law.congr _ fun _ _ => mul_comm _ _)

theorem split_pairs (R : ℕ) (F : ℕ → ℕ → ℝ) (hn : ∀ i j, 0 ≤ F i j) :
    ∑ i ∈ Ico 1 R, ∑ j ∈ Ico 1 R, F i j ≤
      triangle R F + triangle R (fun i j => F j i) := by
  let G := fun i j => if i ≤ j then F i j else 0
  let H := fun i j => if i ≤ j then F j i else 0
  have he (A : ℕ → ℕ → ℝ) :
      (∑ i ∈ Ico 1 R, ∑ j ∈ Ico 1 R, if i ≤ j then A i j else 0) = triangle R A := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_Ico.mp hi
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    (show F i j ≤ G i j + H j i by
      unfold G H
      split_ifs <;> first | omega | linarith [hn i j])).trans_eq ?_
  simp only [sum_add_distrib]
  rw [← he F,← he (fun i j => F j i),sum_comm (f := fun i j => H j i)]

def allPairs (ht : VertexTransitive X) (e : V) (p : Plan) (v z : V) (o : CutWord X p R c) :=
  ∑ a ∈ coreSlots p R 1 0, ∑ b ∈ coreSlots p R 1 0,
    orbitPair X (coreMap ht e 1 o a) (coreMap ht e 1 o b) v z

theorem allPairs_eq (ht : VertexTransitive X) (e : V) (v z : V) (o : CutWord X p R c) :
    allPairs ht e p v z o = ∑ a : Fin (p.radius+3), ∑ b : Fin (p.radius+3),
      ∑ i ∈ Ico 1 R, ∑ j ∈ Ico 1 R, posPair ht e p (a,b) v z o i j := by
  simp only [allPairs,coreSlots,Nat.sub_zero,sum_product,coreMap,slotMap,recording,one_smul,posPair]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  simp_rw [sum_comm (s := Ico 1 R) (t := univ)]

theorem Selected.both_orders (s : Selected ht e p α ε H C u L b₀ w R) (hc : c.fits R)
    (a : Pair p.radius) (ht' : 0 ≤ t) (hd : best (walkMetric ht e p w) v v' ≤ exp (-t)) :
    (cutLaw ht e p R c w).mean
      (fun o => ∑ i ∈ Ico 1 R, ∑ j ∈ Ico 1 R, posPair ht e p a v v' o i j) ≤
      2*((R:ℝ)*trianglePrice u p.radius C α * exp (-(spreadRate α C * t))) := by
  let P := cutLaw ht e p R c w
  have hh (o : CutWord X p R c) : (fun i j => posPair ht e p a v v' o j i) =
      posPair ht e p a.swap v' v o := by
    funext i j
    exact orbit_swap _ _ _ _ _
  refine (P.mono fun o => split_pairs R (posPair ht e p a v v' o)
    (fun _ _ => pair_nonneg _ _ _ _ _)).trans ?_
  simp_rw [hh]
  rw [Law.plus,two_mul]
  exact add_le_add (s.triangle_bound hc a ht' hd)
    (s.triangle_bound hc a.swap ht' (by rw [walk_symm]; exact hd))

end LinearCycles.Pieces
end
