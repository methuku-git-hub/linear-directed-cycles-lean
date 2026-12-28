module

public import LinearCycles.LongPortion

/-! Treat an arbitrary fixed word before and after the long portion. The first slot determines a target set, and the last slot remains equivariant after appending the fixed suffix. -/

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

def vicinity (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (n : ℕ) (i : Pair p.radius) (x : List (Letters X p)) :=
  near (metricEdges ht e p.radius p.horizon p.tags w) (first e p.radius i x) (2*p.beta*n)

def closeSlot (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (n : ℕ) (i : Pair p.radius) (x : List (Letters X p)) : ℝ :=
  if last ht e p.radius i x ∈ vicinity ht e p w n i x then 1 else 0

theorem extended_slot (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (i : Pair p.radius) (y : List (Letters X p)) :
    (model ht e p w).LastSlot X e (fun x => last ht e p.radius i (x++y)) := by
  constructor
  · intro x
    refine ⟨frame ht e x,rfl,fun z hz => ?_⟩
    rw [List.append_assoc]
    exact final_append ht e _ _ _ (by simp; omega)
  intro g hg
  refine ⟨rotate g,preserved ht e p w g hg,fun x hx => ?_⟩
  have he : turn (rotate g) x ++ y = turn (rotate g) (x++y) := by
    cases x with
    | nil => simp at hx
    | cons => rfl
  rw [he]
  exact final_turn ht e _ _ g hg _

theorem Selected.slot_bound (s : Selected ht e p α ε H C u L b w R)
    (hn : p.cutoff ≤ n) (hl : n ≤ 3*l) (hl' : l < R)
    (i : Pair p.radius) (z y : List (Letters X p)) :
    (model ht e p w).keptAvg l (fun x => closeSlot ht e w n i (z++x++y)) ≤
      8*exp (-(α*n)/1000) := by
  let S := fun x : List (Letters X p) =>
    (vicinity ht e p w n i (z++x)).image (fun a => (frame ht e z)⁻¹ • a)
  have hs (x u : List (Letters X p)) (hx : 0 < x.length) : S (x++u) = S x := by
    unfold S vicinity first
    rw [← List.append_assoc,initial_append _ _ _ (by simp; omega)]
  have hv (x) : ((S x).card:ℝ) ≤ 2*exp (2*p.beta*n) := by
    exact le_trans (Nat.cast_le.mpr card_image_le) (metric_volume ht e _ _ _ w _ _)
  refine le_trans ?_ (s.portion_bound hn hl hl' (extended_slot ht e p w i y) hs hv)
  apply kept_mono
  intro x hx
  have hp := s.plan.bounds.geo
  have hx' : 0 < (z++x).length := by simp; omega
  unfold closeSlot
  split
  next h =>
    apply le_of_eq
    symm
    apply ite_eq_left
    refine mem_image.mpr ⟨last ht e p.radius i (z++x++y),?_,?_⟩
    · unfold vicinity first at *
      rw [initial_append _ _ _ hx'] at h
      exact h
    rw [List.append_assoc,last,final_append _ _ _ _ _ (by simp; omega),inv_smul_smul]
  split <;> norm_num

end LinearCycles.Pieces
end
