module

public import LinearCycles.BothSum
public import LinearCycles.SuccessTriple

/-! Total information charge for all three kinds of crossing intervals. A length-zero middle word gives empty sums for the two single-join terms. -/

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
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}

variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}
variable {K₁ K₂ : Kernel V} {q₀ : ℕ} {o v₀ y₀ : V}
variable {J : p.sizes} {z' : List (Letters X p)}

def seamSaving (J m : ℕ) := exp (2*(m:ℝ)+1-J)

def infoSum (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (U : V → Finset V) : GuessCost X p :=
  fun g _ x r y => seamSaving J.val r.length *
    (sideSum ht e p w true x r + sideSum ht e p w false r y + bothSum ht e p w U g x r y)

theorem infoSum_nn (g : Aut X) (i : ℕ) (x r y : List (Letters X p)) :
    0 ≤ infoSum ht e p w J U g i x r y :=
  mul_nonneg (exp_pos _).le (add_nonneg (add_nonneg (sideSum_nn _ _ _) (sideSum_nn _ _ _))
    (bothSum_nn _ _ _))

theorem Selected.info_sum (s : Selected ht e p α ε H C u L b w R)
    (hl : l < R) (hm : m < R) (hk : k < R)
    (hu : ∀ b, ((U b).card:ℝ) ≤ d) (hd : 1 ≤ d)
    (g : Aut X) (J : p.sizes) (i : ℕ) :
    triple (model ht e p w) l m k (infoSum ht e p w J U g) i ≤
      seamSaving J.val m * ((R:ℝ)^2*(32*d)) := by
  let D := model ht e p w
  let F := fun x r y => sideSum ht e p w true x r + sideSum ht e p w false r y +
    bothSum ht e p w U g x r y
  have he : triple D l m k (infoSum ht e p w J U g) i =
      seamSaving J.val m * D.keptAvg l (fun x => D.keptAvg m fun r => D.keptAvg k (F x r)) := by
    rw [← D.kept_scale]
    refine D.kept_congr fun x _ => ?_
    rw [← D.kept_scale]
    refine D.kept_congr fun r hr => ?_
    rw [← D.kept_scale]
    exact D.kept_congr fun y _ => by rw [infoSum,hr]
  refine he.trans_le (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  unfold F
  simp only [D.kept_plus,D.kept_const (s.advance.1 k hk).1,
    D.kept_const (s.advance.1 l hl).1]
  have hx := s.side_sum hl hm true
  have hy := s.side_sum hm hk false
  have hz := s.both_sum hl hm hk hu g
  refine (add_le_add (add_le_add hx hy) hz).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (R:ℝ))]

end LinearCycles.Pieces
end
