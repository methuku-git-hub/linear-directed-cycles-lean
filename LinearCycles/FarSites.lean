module

public import LinearCycles.PreparedCores
public import LinearCycles.ConditionalDistance

/-! For a translated core, a prescribed vertex far from both ends has small conditional probability in every slot, including those at the ends. -/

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
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}
variable {offset : I → ℕ} {a₄ : I}
variable {D₂ : ℕ} {a₁ : Place p}
open Filter

def FarBound (r D₂ N : ℕ) :=
  pointCost r * decay (1/400) (deepWidth N) ≤ Sites.cutoff N (3*D₂)

theorem far_bound (r D₂ : ℕ) : ∀ᶠ N in atTop, FarBound r D₂ N := by
  filter_upwards [eventually_ge_atTop 1,
    deep_saving (by norm_num : (0:ℝ) < 1/400) (pointCost_pos r) (3*D₂)] with N hn hh
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [FarBound,Sites.cutoff,← one_div,le_div_iff₀ (by positivity)]
  exact hh _ le_rfl

theorem FarBound.rate (hf : FarBound p.radius D₂ N) (k : ℕ) :
    distanceRate p k (deepWidth N) ≤ Sites.cutoff N (3*D₂) := by
  refine (distance_price _ _ _).trans (le_trans ?_ hf)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pointCost_pos _).le
    (decay_le (by norm_num) _)) (decay_pos _ _).le

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (hs : FitsCore R c (i,j)) (ho : o ∈ A)
    (hf : FarBound p.radius D₂ N)
include s h hs ho hf

theorem CoreClass.far_slot (hl : best (walkMetric ht e p w)
      (g • position ht e i (List.ofFn o.2)) v ≤ exp (-(deepWidth N:ℝ)))
    (hr : best (walkMetric ht e p w)
      (g • position ht e (R-j) (List.ofFn o.2)) v ≤ exp (-(deepWidth N:ℝ)))
    (ha : a₁ ∈ (h.sites N g).slots) :
    (h.sites N g).point a₁ v ≤ Sites.cutoff N (3*D₂) := by
  let b := g⁻¹ • v
  have he (x : V) : best (walkMetric ht e p w) (g • x) v = best (walkMetric ht e p w) x b := by
    simpa only [smul_inv_smul] using walk_translate ht e p w g x (g⁻¹ • v)
  rw [he] at hl hr
  rw [walk_symm] at hr
  have ha' : i ≤ a₁.1 ∧ a₁.1 < R-j := mem_Ico.mp (mem_product.mp ha).1
  have hh : (h.sites N g).point a₁ v = classMean (cutLaw ht e p R c w) A
      (visitTest ht e a₁.1 a₁.2 b) := by
    simp only [Sites.Family.point,CoreClass.sites,classLaw_mean]
    apply class_congr
    intro z _
    simp only [coreMap,slotMap,recording,atVertex,visitTest,b,eq_inv_smul_iff]
    rfl
  rw [hh]
  by_cases hu : a₁.1-i ≤ R-j-(a₁.1+1)
  · have hh := h.distance_left s hs ho (by omega : i+j+2*(a₁.1-i)+1 ≤ R)
      (Nat.cast_nonneg _) a₁.2 b hl
    rw [show i+(a₁.1-i) = a₁.1 by omega] at hh
    exact hh.trans (hf.rate _)
  have hh := h.distance_right s hs ho (by omega : i+j+2*(R-j-(a₁.1+1))+1 ≤ R)
    (Nat.cast_nonneg _) a₁.2 b hr
  rw [show R-(j+(R-j-(a₁.1+1)+1)) = a₁.1 by omega] at hh
  exact hh.trans (hf.rate _)

end LinearCycles.Pieces
end
