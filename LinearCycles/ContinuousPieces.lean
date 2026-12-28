module

public import LinearCycles.WalkSelection

/-! Continuity of every raw atom, proper interval product and provisional
endpoint numerator when all shorter tests vary continuously. -/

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

theorem prod_cont {I : Type} (s : Finset I) {f : I → (Edge X → ℝ) → ℝ}
    (h : ∀ i ∈ s, ContinuousWithinAt (f i) (domain (Edge X)) w) :
    ContinuousWithinAt (fun q => ∏ i ∈ s, f i q) (domain (Edge X)) w :=
  tendsto_finsetProd s h

variable (hw : w ∈ domain (Edge X))
include hw

theorem raw_cont (ht : VertexTransitive X) (e : V) (p : Plan) (z : Fin n → Letters X p) :
    ContinuousWithinAt (fun q => (raw (model ht e p q).law n).mass z)
      (domain (Edge X)) w :=
  prod_cont (f := fun i q => (draw ht e p.radius q p.tags).mass (z i))
    univ (fun i _ => draw_continuous ht e p.radius p.tags (z i) w hw)

theorem avg_cont (ht : VertexTransitive X) (e : V) (p : Plan)
    {f : (Edge X → ℝ) → List (Letters X p) → ℝ}
    (hc : ∀ x, x.length = n → ContinuousWithinAt (fun q => f q x) (domain (Edge X)) w) :
    ContinuousWithinAt (fun q => avg (model ht e p q).law n (f q)) (domain (Edge X)) w := by
  unfold avg Law.mean
  apply continuousWithinAt_finsetSum
  exact fun z _ => (raw_cont hw ht e p z).mul (hc (List.ofFn z) List.length_ofFn)

def Earlier (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) (n : ℕ) :=
  ∀ y : List (Letters X p), 0 < y.length → y.length < n →
    ContinuousWithinAt (fun q => (model ht e p q).test y) (domain (Edge X)) w

variable (hc : Earlier ht e p w n)
include hc

theorem pre_cont (hx : x.length = n) : ContinuousWithinAt
    (fun q => (model ht e p q).pre (model ht e p q).test x) (domain (Edge X)) w := by
  refine ContinuousWithinAt.mul ?_ (early_continuous ht e p x w hw)
  unfold strict internal factors
  apply prod_cont
  intro i hi
  apply hc
  · obtain ⟨_,ha,hb⟩ := mem_inside.mp (mem_of_mem_erase hi)
    rw [part_length _ _ hb]; omega
  · exact (proper_length hi).trans_eq hx

theorem provisional_cont : ContinuousWithinAt
    (fun q => (model ht e p q).provisional n) (domain (Edge X)) w :=
  avg_cont hw ht e p (f := fun q => (model ht e p q).pre (model ht e p q).test)
    (fun _ hx => pre_cont hw hc hx)

theorem observation_continuous (hp : 0 < (model ht e p w).provisional n) (v : V) :
    ContinuousWithinAt (fun q => (model ht e p q).observed (model ht e p q).test n v)
      (domain (Edge X)) w := by
  unfold observed
  refine ContinuousWithinAt.div ?_ (provisional_cont hw hc) hp.ne'
  apply avg_cont hw ht e p
  intro y hy
  change ContinuousWithinAt (fun q => if endpoint ht e y = v then
    (model ht e p q).pre (model ht e p q).test y else 0) _ _
  by_cases hv : endpoint ht e y = v
  · simp only [ite_eq_left hv]
    exact pre_cont hw hc hy
  simp only [ite_eq_right hv]
  exact continuousWithinAt_const

end LinearCycles.Pieces
end
