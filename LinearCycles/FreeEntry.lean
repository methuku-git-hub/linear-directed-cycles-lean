module

public import LinearCycles.CorePoint
public import LinearCycles.SegmentAtom

/-! Endpoint tests under the retained law with free ends. The slot estimate splits off one piece and uses the column sum to preserve the atom bound. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.free_test (hl : shortEnd u < k) (hk : k < R) (g : Aut X)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (model ht e p w).keptAvg k (fun x => f (g • endpoint ht e x)) ≤
      exp (-(α*k)/100) * ∑ v, f v := by
  let D := model ht e p w
  have hh := Model.atom (framed ht e p w) ht (tag_data ht e w s.plan.bounds) (s.plan.long hl)
    (fun m hm => s.advance.1 m (by omega)) s.plan.bounds.small
  have h (x : List (Letters X p)) : weight D.test x * f (g • endpoint ht e x) =
      ∑ v, atEnd D.last (weight D.test) v x * f (g • v) := by
    simp only [atEnd,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    rfl
  change (avg D.law k (fun x => weight D.test x * f (g • endpoint ht e x))) / D.sigma k ≤ _
  simp_rw [h]
  rw [avg_sum D.law k univ (fun v x => atEnd D.last (weight D.test) v x * f (g • v)),
    div_le_iff₀ (s.advance.1 _ hk).1,Finset.mul_sum,Finset.sum_mul]
  have he : (∑ v, exp (-(α*k)/100) * f v * D.sigma k) =
      ∑ v, exp (-(α*k)/100) * f (g • v) * D.sigma k :=
    (Fintype.sum_equiv g.val _ _ fun _ => rfl).symm
  rw [he]
  refine sum_le_sum fun v _ => ?_
  rw [avg_scale_right,mul_right_comm _ (f _) (D.sigma _)]
  exact mul_le_mul_of_nonneg_right (hh v) (hf _)

theorem Selected.free_finish (hl : shortEnd u < k) (hk : k+1 < R)
    (a₀ : Fin (p.radius+3)) (g : Aut X) (v : V) :
    (model ht e p w).keptAvg (k+1) (finishHit ht e p a₀ g v) ≤ 2*exp (-(α*k)/100) := by
  let D := model ht e p w
  have hh := s.free_test hl (by omega) g (fun b => oneSlot ht e p w a₀ b v)
    (fun b => oneSlot_nn _ _ _ _ _ _ _)
  rw [s.slot_col,mul_one] at hh
  refine (D.kept_split s.advance.1 s.plan.bounds.small hk (F := finishHit ht e p a₀ g v)
    (fun _ => (atVertex_unit _ _).1)).trans ?_
  refine mul_le_mul_of_nonneg_left (le_trans (D.kept_mono ?_) hh) (by norm_num)
  intro x _
  have he := oneSlot_mean ht e p w a₀ (g * frame ht e x) v
  rw [mul_smul,← show endpoint ht e x = frame ht e x • e from rfl] at he
  rw [← he]
  refine D.kept_mono fun y hy => ?_
  rw [finishHit,final_append _ _ _ _ _ (by omega),mul_smul]

theorem Selected.free_start_step (hl : shortEnd u < k) (hk : k+1 < R)
    (a₀ : Fin (p.radius+3)) (b v u₀ : V) :
    (model ht e p w).keptAvg (k+1) (rawBack ht e w a₀ v u₀ b) ≤
      2*exp (-(α*k)/100) * oneSlot ht e p w a₀ b v := by
  let D := model ht e p w
  have he := oneSlot_first ht e p w a₀ (shift ht e b) v
  rw [shift_eq] at he
  rw [Nat.add_comm k 1]
  refine (D.kept_split s.advance.1 s.plan.bounds.small (by omega : 1+k < R)
    (F := rawBack ht e w a₀ v u₀ b)
    (fun _ => mul_nonneg (atVertex_unit _ _).1 (atVertex_unit _ _).1)).trans ?_
  rw [mul_assoc 2,← he,← D.kept_scale 1 (exp (-(α*k)/100))]
  refine mul_le_mul_of_nonneg_left (D.kept_mono ?_) (by norm_num)
  intro x hx
  have hh := s.free_test hl (by omega) (shift ht e b * frame ht e x) (atVertex u₀)
    (fun _ => (atVertex_unit _ _).1)
  rw [atVertex_sum,mul_one] at hh
  rw [mul_comm (exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (atVertex_unit _ _).1)
  rw [← D.kept_scale]
  exact D.kept_mono fun y _ => by rw [rawBack,initial_append _ _ _ (by omega : 0 < x.length),
    endpoint_append,mul_smul]

theorem Selected.free_start (hl : shortEnd u < k) (hk : k+1 < R)
    (a₀ : Fin (p.radius+3)) (v u₀ : V) :
    ∑ b, (model ht e p w).keptAvg (k+1) (rawBack ht e w a₀ v u₀ b) ≤ 2*exp (-(α*k)/100) := by
  refine (sum_le_sum fun b _ => s.free_start_step hl hk a₀ b v u₀).trans ?_
  rw [← Finset.mul_sum,s.slot_col,mul_one]

end LinearCycles.Pieces
end
