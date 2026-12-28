module

public import LinearCycles.JointRate
public import LinearCycles.ShortExterior

/-! The conditional point estimate with its distance term at either end. The hypotheses on best are equivalent to lower bounds on distance when the weight is positive. -/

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

theorem FitsCore.two (h : FitsCore R c d) (hr : 4 ≤ R) : d.1+d.2+2 ≤ R := by
  have hp : (4:ℝ) ≤ R := by exact_mod_cast hr
  have he : (R:ℝ)^((1:ℝ)/10000) ≤ (R:ℝ)/2 := by
    refine (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (R:ℝ))
      (by norm_num : (1:ℝ)/10000 ≤ 1/2)).trans ?_
    rw [← Real.sqrt_eq_rpow,sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  have hh : 2*(d.1+d.2) ≤ R := by
    exact_mod_cast (by linarith [h.2.2.2.trans he] : (2:ℝ)*((d.1+d.2:ℕ):ℝ) ≤ R)
  omega

variable (s : Selected ht e p α ε H C u L b₀ w R)
variable (h : CoreClass ht e p R c w C n (i,j) A) (hs : FitsCore R c (i,j))
variable (ho : o ∈ A) (hl : i+j+2*k+1 ≤ R) (hp : 0 ≤ t)
include s h hs ho hl hp

theorem CoreClass.distance_left (a₀ : Fin (p.radius+3)) (v : V)
    (hd : best (walkMetric ht e p w) (position ht e i (List.ofFn o.2)) v ≤ exp (-t)) :
    classMean (cutLaw ht e p R c w) A (visitTest ht e (i+k) a₀ v) ≤ distanceRate p k t := by
  have hu : i+j+2 ≤ R := hs.two (by have := s.scale.2; omega)
  have hr : i+j+(k+1) < R := by omega
  let g := frame ht e ((List.ofFn o.2).take i)
  have hf : ∀ y, 0 ≤ finishHit ht e p a₀ g v y := fun _ => (atVertex_unit _ _).1
  have hh := s.joint_rate (by omega : 2*k+1 ≤ R-(i+j)) hp hd
    (s.finish_hit (by omega : k+1 < R) a₀ g v) (s.distant_finish (by omega) a₀ g v)
  refine le_trans (le_of_eq ?_) ((h.left_mean s (Nat.succ_pos k) hr hf).trans hh)
  unfold classMean
  refine congrArg (· / _) (sum_congr rfl fun z hz => ?_)
  have he := congrArg (fun z => z.2.left) (h.same z hz o ho)
  change (List.ofFn z.2).take i = (List.ofFn o.2).take i at he
  rw [from_left ht e (by omega : i+k < R),he]

theorem CoreClass.distance_right (a₀ : Fin (p.radius+3)) (v : V)
    (hd : best (walkMetric ht e p w) v (position ht e (R-j) (List.ofFn o.2)) ≤ exp (-t)) :
    classMean (cutLaw ht e p R c w) A (visitTest ht e (R-(j+(k+1))) a₀ v) ≤ distanceRate p k t := by
  have hu : i+j+2 ≤ R := hs.two (by have := s.scale.2; omega)
  have hr : i+j+(k+1) < R := by omega
  have hg : ∀ b y, 0 ≤ startHit ht e p a₀ v b y := fun _ _ => (atVertex_unit _ _).1
  have he : (cutExterior ht e p R c (i,j) o).2.base = position ht e (R-j) (List.ofFn o.2) := by
    simp only [cutExterior,exterior,outsideData,List.length_ofFn,cut_prefix _ (by omega : i ≤ R-j),position]
  rw [← he] at hd
  rw [funext (from_right ht e (by omega : j+k < R) a₀ v (c := c))]
  exact (h.right_mean s (Nat.succ_pos k) hr ho hg (startHit_free _ _ _ _)).trans
    (s.joint_rate (by omega : 2*k+1 ≤ R-(i+j)) hp hd
      (s.start_hit (by omega : k+1 < R) a₀ v _) (s.distant_start (by omega) a₀ v _))

end LinearCycles.Pieces
end
