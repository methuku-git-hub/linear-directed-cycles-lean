module

public import LinearCycles.CrossProbe

/-! Enumerate all possible lengths relative to the two joins. A zero first or last portion permits a crossing of only one join. -/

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
variable {Y : List (Letters X p) → ℕ → ℝ} {N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}
variable {P : Law T} {G : T → List (Letters X p)} {D : Model (Letters X p) V}
variable {side : Bool}
variable {J : p.sizes} {y z' r' : List (Letters X p)} {m₀ : ℕ}
variable {j₁ : Fin ((cutWindow B R).right+1)}
open Geometry
variable {Y₀ : List (Letters X p) → V} {S₀ : List (Letters X p) → Finset V}
variable {i₀ : Pair p.radius}
variable {A : Type} [Fintype A] {Q : Law A} {G' : A → List (Letters X p)}
variable {l₁ l₂ l₃ : ℕ}
variable {v₁ : Bool × ℕ × ℕ × ℕ}

def layouts (R n : ℕ) :=
  (univ ×ˢ range (n+1) ×ˢ range (n+1) ×ˢ range (n+1) : Finset (Bool × ℕ × ℕ × ℕ)).filter
    (fun v => v.2.1+v.2.2.1+v.2.2.2 = n ∧ v.2.1 < R ∧ v.2.2.1 < R ∧ v.2.2.2 < R)

theorem layout_in (side : Bool) (hs : l₁+l₂+l₃ = n) (h₁ : l₁ < R) (h₂ : l₂ < R) (h₃ : l₃ < R) :
    (side,l₁,l₂,l₃) ∈ layouts R n := by
  refine mem_filter.mpr ⟨?_,hs,h₁,h₂,h₃⟩
  simp only [mem_product,mem_univ,mem_range]
  exact ⟨trivial,by omega⟩

theorem layout_card (R n : ℕ) : (layouts R n).card ≤ 2*(n+1)^3 := by
  refine le_trans (card_filter_le _ _) ?_
  simp only [card_product,card_univ,Fintype.card_bool,card_range]
  exact le_of_eq (by ring)

def fare (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (v : Bool × ℕ × ℕ × ℕ) (x r y : List (Letters X p)) :=
  probe false v.2.1 (fun z => twoPieces ht e p w n v.1 v.2.2.1 v.2.2.2 z r y) x

theorem fare_nn (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (v : Bool × ℕ × ℕ × ℕ) (x r y : List (Letters X p)) :
    0 ≤ fare ht e p w n v x r y :=
  (probe_unit (fun _ => two_unit _ _ _ _ _ _ _ _ _ _ _) _ _ _).1

def geometryLoss (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (R : ℕ) (x r y : List (Letters X p)) :=
  ∑ n ∈ Icc p.cutoff (3*R), ∑ v ∈ layouts R n, fare ht e p w n v x r y

theorem geometryLoss_nn (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (R : ℕ) (x r y : List (Letters X p)) :
    0 ≤ geometryLoss ht e p w R x r y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fare_nn _ _ _ _ _ _ _ _ _

theorem geometry_charge (hx : x.length < R) (hr : r'.length < R) (hy : y.length < R)
    (h₁ : l₁ ≤ x.length) (h₂ : l₂ ≤ r'.length) (h₃ : l₃ ≤ y.length)
    (hn : p.cutoff ≤ n) (hs : l₁+l₂+l₃ = n)
    (hc : closeWord ht e p w n
      (portion false l₁ x ++ portion side l₂ r' ++ portion true l₃ y) = 1) :
    1 ≤ geometryLoss ht e p w R x r' y := by
  have hu := layout_in side hs (h₁.trans_lt hx) (h₂.trans_lt hr) (h₃.trans_lt hy)
  have hd : n ∈ Icc p.cutoff (3*R) := mem_Icc.mpr ⟨hn,by omega⟩
  refine le_trans ?_ (single_le_sum
    (f := fun n => ∑ v ∈ layouts R n, fare ht e p w n v x r' y)
    (fun _ _ => sum_nonneg fun _ _ => fare_nn _ _ _ _ _ _ _ _ _) hd)
  refine le_trans ?_ (single_le_sum (f := fun v => fare ht e p w n v x r' y)
    (fun _ _ => fare_nn _ _ _ _ _ _ _ _ _) hu)
  simp only [fare,probe,ite_eq_left h₁,twoPieces,ite_eq_left (And.intro h₂ h₃),hc,le_refl]

end LinearCycles.Pieces
end
