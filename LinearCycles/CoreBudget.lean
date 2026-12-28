module

public import LinearCycles.EdgeSum

/-! Charge consecutive gaps against the drop in the remaining score. Subadditivity of the power handles the other part of the charge. -/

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

theorem scale_split (p : Plan) (l i j : ℕ) :
    2*coreScale p l (i+j) ≤ coreScale p l i * expansion p (l-i) j := by
  unfold coreScale expansion
  rw [mul_left_comm,← exp_add,Nat.sub_sub]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [curved_sub i j])) (by norm_num)

theorem Selected.core_budget (s : Selected ht e p α ε H C u L b₀ w R)
    (dir : Bool) (hl : 2*N ≤ l+1) (hn : N < R) (hd : 1 ≤ D)
    (hs : ShellCount (walkMetric ht e p w) S B) (hb : 0 ≤ B)
    (ht' : Encounters.tail (gapCost p.radius (1/400) B) D N ≤ 1/2) :
    CoreVisitBudget ht e p w dir l N D ((p.radius+3:ℕ):ℝ) (insideSet S)
      (gapCost p.radius (1/400) B) := by
  have hp : (0:ℝ) < 1/400 := by norm_num
  refine ⟨tax_charge ht e p w,insideSet_nn S,readHits_cap ht e S dir,
    by exact_mod_cast (by omega : 1 ≤ p.radius+3),hd,fun _ => (exp_pos _).le,
    coreScale_zero p l,gapCost_nn _ hp hb,ht',?_⟩
  intro i j hj hu
  obtain _|k := j
  · omega
  let T := gapCost p.radius (1/400) B (k+1)
  have ht₀ : 0 ≤ T := gapCost_nn _ hp hb _
  have he := expand_pos p (l-i) (k+1)
  refine ⟨T / expansion p (l-i) (k+1),fun v => ?_,?_⟩
  · rw [le_div_iff₀' he]
    exact s.core_edge (by omega) (by omega) dir v hs hb
  rw [← mul_div_assoc,div_le_iff₀ he]
  exact (mul_le_mul_of_nonneg_right (scale_split p l i _) ht₀).trans_eq (mul_right_comm _ _ _)

theorem CoreClass.set_moment (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (hf : FitsCore R c (i,j))
    (hd : 1 ≤ D) (hs : ShellCount (walkMetric ht e p w) S B) (hb : 0 ≤ B)
    (ht' : ∀ N, Encounters.tail (gapCost p.radius (1/400) B) D N ≤ 1/2) :
    classMean (cutLaw ht e p R c w) A
      (fun z => exp (Encounters.rate ((p.radius+3:ℕ):ℝ) D / 2 *
        coreCount ht e i j (insideSet S) true (R-(i+j)) z)) ≤ 12 := by
  have hu : i+j+2 ≤ R := hf.two (by have := s.scale.2; omega)
  let k := (R-(i+j))/2
  let l := R-(i+j)-k
  have he : i+j+k+l = R := by unfold k l; omega
  have hk : 0 < k := by unfold k; omega
  have hl : 0 < l := by unfold l k; omega
  exact h.full_moment s he hk hl
    (s.core_budget true (by unfold k; omega) (by omega) hd hs hb (ht' _))
    (s.core_budget false (by unfold l k; omega) (by omega) hd hs hb (ht' _))

end LinearCycles.Pieces
end
