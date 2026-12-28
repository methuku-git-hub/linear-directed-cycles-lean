module

public import LinearCycles.PairFrames
public import LinearCycles.VisitGap

/-! The metric dominates both forward and backward raw hit probabilities, including initial and terminal slots. -/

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

def metricFactor (p : Plan) (m : ℕ) := 4*((p.radius+3:ℕ):ℝ)^2 * exp (3*(m:ℝ))

theorem raw_finish (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (a₀ : Fin (p.radius+3)) (g : Aut X) (v : V) (hk : k < p.horizon) :
    avg (model ht e p w).law (k+1) (finishHit ht e p a₀ g v) ≤
      metricFactor p (k+1) * best (walkMetric ht e p w) (g • e) v := by
  let a : Slots p.horizon (p.radius+3) := (⟨k,hk⟩,⟨0,by omega⟩,a₀)
  have hh := raw_pair (sampled_st ht e p.radius p.horizon p.tags w) a (g • e) v
  refine le_trans (le_of_eq ?_) hh
  rw [sampled_sum]
  have he (b : V) : rawSlots ht e p w (gap a) a.2 (g • e) v (shift ht e b) =
      if b = g • e then rawSlots ht e p w (gap a) a.2 (g • e) v g else 0 := by
    split
    next h => subst b; exact (rawSlots_align _ _ _ _ _ _ _ _ _).symm
    next h =>
      simp only [rawSlots,show a.2.1.val = 0 from rfl,initial_zero,shift_eq,atVertex,
        ite_eq_right h,zero_mul,avg_const]
  simp only [he,sum_ite_eq',mem_univ,ite_true]
  unfold rawSlots
  apply avg_congr
  intro x _
  rw [show a.2.1.val = 0 from rfl,initial_zero,atVertex,ite_eq_left rfl,one_mul]
  rfl

def rawBack (ht : VertexTransitive X) (e : V) (_w : Edge X → ℝ) (a₀ : Fin (p.radius+3))
    (v u₀ b : V) (x : List (Letters X p)) :=
  atVertex v (shift ht e b • initial e p.radius a₀.val x) *
    atVertex u₀ (shift ht e b • endpoint ht e x)

theorem raw_start (ht : VertexTransitive X) (e : V) (hw : w ∈ domain (Edge X))
    (a₀ : Fin (p.radius+3)) (v u₀ : V) (hk : k < p.horizon) :
    ∑ b, avg (model ht e p w).law (k+1) (rawBack ht e w a₀ v u₀ b) ≤
      metricFactor p (k+1) * best (walkMetric ht e p w) v u₀ := by
  let a : Slots p.horizon (p.radius+3) := (⟨k,hk⟩,a₀,⟨p.radius+1,by omega⟩)
  have hh := raw_pair (sampled_st ht e p.radius p.horizon p.tags w) a v u₀
  refine le_trans (le_of_eq ?_) hh
  rw [sampled_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold rawSlots
  rw [show gap a = k+1 from rfl]
  unfold avg
  apply Law.congr
  intro z hz
  have he := terminal_slot (p := p) hw (raw_support (ht := ht) (P := p.tags) hz)
  dsimp only
  rw [show a.2.2.val = p.radius+1 from rfl,he]
  rfl

end LinearCycles.Pieces
end
