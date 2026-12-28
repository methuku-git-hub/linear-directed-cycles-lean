module

public import LinearCycles.CrossGeometry

/-! At a prescribed offset the prefix or suffix test pays for the crossing regardless of which of the three portions is longest. -/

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

def crossCost (p : Plan) (α : ℝ) (C B n : ℕ) :=
  2*probeCost C B n (slotPrice p (crossAlpha α C B) n)

theorem slot_nn (p : Plan) (α : ℝ) (n : ℕ) : 0 ≤ slotPrice p α n := by
  unfold slotPrice
  positivity

theorem cross_nn (p : Plan) (α : ℝ) (C B n : ℕ) : 0 ≤ crossCost p α C B n :=
  mul_nonneg (by norm_num) (probeCost_nn _ _ _ (slot_nn _ _ _))

theorem LocalEnd.close (h : LocalEnd (model ht e p w) C B side P G)
    (s : Selected ht e p α ε H C u L b w R)
    (hn : p.cutoff ≤ n) (hl : n ≤ 3*l) (hl' : l < R) (hu : l ≤ n)
    (z y : List (Letters X p)) :
    P.mean (fun t => probe side l (fun x => closeWord ht e p w n (z++x++y)) (G t)) ≤
      crossCost p α C B n := by
  have hp := s.plan.bounds.geo
  have hs := s.close_bound hn hl hl' z y
  have he := slot_rate p C B n s.plan.bounds.alpha.le
  have hd := slot_nn p (crossAlpha α C B) n
  refine le_trans (h (by omega : 0 < l) (F := fun x => closeWord ht e p w n (z++x++y))
    (fun x => close_unit _ _ _ _ _ _) hd (hs.trans he.1) (hs.trans he.2)) ?_
  have hf : 0 ≤ localFactor C B := by linarith [factor_big C B]
  unfold crossCost probeCost
  gcongr

def twoPieces (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (side : Bool) (l₂ l₃ : ℕ) (x r y : List (Letters X p)) :=
  if l₂ ≤ r.length ∧ l₃ ≤ y.length then
    closeWord ht e p w n (x ++ portion side l₂ r ++ portion true l₃ y)
  else 0

theorem two_unit (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (side : Bool) (l₂ l₃ : ℕ) (x r y : List (Letters X p)) :
    0 ≤ twoPieces ht e p w n side l₂ l₃ x r y ∧ twoPieces ht e p w n side l₂ l₃ x r y ≤ 1 := by
  unfold twoPieces
  split
  · exact close_unit _ _ _ _ _ _
  norm_num

theorem two_middle (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (side : Bool) (l₂ l₃ : ℕ) (x r y : List (Letters X p)) :
    twoPieces ht e p w n side l₂ l₃ x r y ≤
      probe side l₂ (fun v => closeWord ht e p w n (x ++ v ++ portion true l₃ y)) r := by
  unfold twoPieces
  split
  next h => rw [probe,ite_eq_left h.1]
  exact (probe_unit (fun _ => close_unit _ _ _ _ _ _) _ _ _).1

theorem two_final (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (side : Bool) (l₂ l₃ : ℕ) (x r y : List (Letters X p)) :
    twoPieces ht e p w n side l₂ l₃ x r y ≤
      probe true l₃ (fun v => closeWord ht e p w n (x ++ portion side l₂ r ++ v ++ [])) y := by
  unfold twoPieces
  split
  next h => simp only [probe,ite_eq_left h.2,List.append_nil,le_refl]
  exact (probe_unit (fun _ => close_unit _ _ _ _ _ _) _ _ _).1

end LinearCycles.Pieces
end
