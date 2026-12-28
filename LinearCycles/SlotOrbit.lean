module

public import LinearCycles.FreeEntry
public import LinearCycles.PairFrames

/-! Use the exact pair probability under a uniform translate as the bounded interval test. The same function gives the raw metric estimate and the two observations in a longer word. -/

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

def slotOrbit (ht : VertexTransitive X) (e : V) (p : Plan) (a : Pair p.radius) (v z : V)
    (x : List (Letters X p)) :=
  orbitPair X (initial e p.radius a.1.val x) (finalAt ht e p.radius a.2.val x) v z

theorem orbit_unit (ht : VertexTransitive X) (x y v z : V) :
    0 ≤ orbitPair X x y v z ∧ orbitPair X x y v z ≤ 1 :=
  ⟨pair_nonneg _ _ _ _ _,(single_le_sum (f := orbitPair X x y v)
    (fun _ _ => pair_nonneg _ _ _ _ _) (mem_univ z)).trans_eq (pair_row ht x y v)⟩

theorem orbit_product (X : Digraph V) (x y v z : V) :
    orbitPair X x y v z = Fintype.card V * (flat (Aut X)).mean
      (fun g => atVertex v (g • x) * atVertex z (g • y)) := by
  unfold orbitPair Law.prob
  congr 1
  apply Law.congr
  intro g _
  simp only [atVertex]
  split_ifs <;> simp_all

theorem slotOrbit_unit (ht : VertexTransitive X) (e : V) (p : Plan)
    (a : Pair p.radius) (v z : V) (x : List (Letters X p)) :
    0 ≤ slotOrbit ht e p a v z x ∧ slotOrbit ht e p a v z x ≤ 1 := orbit_unit ht _ _ _ _

theorem slotOrbit_raw (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (a : Pair p.radius) (v z : V) (hk : k < p.horizon) :
    avg (model ht e p w).law (k+1) (slotOrbit ht e p a v z) ≤
      metricFactor p (k+1) * best (walkMetric ht e p w) v z := by
  let i : Slots p.horizon (p.radius+3) := (⟨k,hk⟩,a)
  have hh := raw_pair (sampled_st ht e p.radius p.horizon p.tags w) i v z
  refine le_trans (le_of_eq ?_) hh
  rw [sampled,pair_average]
  rfl

theorem slotOrbit_at (ht : VertexTransitive X) (e : V) (a : Pair p.radius) (v z : V)
    (x : List (Letters X p)) (hi : i ≤ j) (hj : j < x.length) :
    orbitPair X (slotVisit ht e p i a.1.val x) (slotVisit ht e p j a.2.val x) v z =
      slotOrbit ht e p a v z (part x i (j+1)) := by
  rw [visit_first ht e hi hj,visit_last ht e hi hj,pair_invariant]
  rfl

theorem kept_average (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (n : ℕ)
    (P : WordTest X p) :
    (model ht e p w).keptAvg n (fun x => (flat (Aut X)).mean (fun g => P g x)) =
      (flat (Aut X)).mean (fun g => (model ht e p w).keptAvg n (P g)) := by
  let D := model ht e p w
  simp only [Law.mean]
  rw [D.kept_sum _ _ (fun g x => (flat (Aut X)).mass g * P g x)]
  simp only [kept_scale,D]

end LinearCycles.Pieces
end
