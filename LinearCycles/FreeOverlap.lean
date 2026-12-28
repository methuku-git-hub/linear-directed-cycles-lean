module

public import LinearCycles.SlotTotals

/-! Free-end exponential moment for either side of a witness. The bound is uniform over the fixed boundary vertex, including sides of length zero. -/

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

theorem Selected.free_mix (s : Selected ht e p α ε H C u L b₀ w R) (hn : N < R)
    (dir : Bool) (v : V) (m : ℕ) (Y : ℕ → WordTest X p)
    (hp : ∀ g x, x.length = N → P g x ≤ (1-∑ b ∈ Icc 1 m, mixWeight b) +
      ∑ b ∈ Icc 1 m, mixWeight b * Y b g x)
    (hy : ∀ b, freePay ht e p w dir N v (Y b) ≤ 12) :
    freePay ht e p w dir N v P ≤ 12 := by
  let t := 1-∑ b ∈ Icc 1 m, mixWeight b
  let H := fun b g x => mixWeight b * Y b g x
  refine (readPay_mono (unit_charge ht e p) w dir v (P := P)
    (Q := fun g x => t * oneTest X p g x + ∑ b ∈ Icc 1 m, H b g x)
    (fun g x hx => by rw [oneTest,mul_one]; exact hp g x hx)).trans ?_
  change freePay ht e p w dir N v (fun g x => t * oneTest X p g x + ∑ b ∈ Icc 1 m, H b g x) ≤ _
  rw [freePay_add,freePay_scale,s.free_one hn,mul_one,freePay,readPay_sum _ _ _ _ _ _ _ _ H]
  have hh (b : ℕ) : freePay ht e p w dir N v (H b) ≤ mixWeight b * 12 := by
    unfold H
    rw [freePay_scale]
    exact mul_le_mul_of_nonneg_left (hy b) (mixWeight_nn b)
  refine (add_le_add le_rfl (sum_le_sum fun b _ => hh b)).trans ?_
  rw [← Finset.sum_mul]
  unfold t
  linarith [mixWeight_sum m]

theorem LinearVisits.word_mix (hv : LinearVisits W U₀ z₁ B)
    (hw : Light W) (hs : ∀ x y, best W x y = best W y x)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hb : 0 ≤ B) (hk : 2 ≤ K)
    (ht : VertexTransitive X) (e : V) (dir : Bool) (g : Aut X) (hx : x.length = N) :
    wordExp ht e p (softHits W ω U₀ z₁) (overlapRate p.radius K ω B) g x ≤
      (1-∑ b ∈ Icc 1 (shellLimit W), mixWeight b) +
      ∑ b ∈ Icc 1 (shellLimit W), mixWeight b * sideTest ht e p (waitLength K b)
        (insideSet (neighborhood W U₀ z₁ b)) dir N g x := by
  have hh := hv.soft_exp hw hs hω hω' hb p.radius hk (coreSlots p N 0 0) (slotMap ht e p g x)
  rw [overlapSum,full_slots _ _ _ _ hx] at hh
  refine hh.trans (add_le_add le_rfl (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (mixWeight_nn _)))
  rw [countNear,full_slots _ _ _ _ hx,slotTotal_read ht e _ dir,hx,ballRate]
  have hm : 1 ≤ ((p.radius+3:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p.radius+3 by omega)
  have hd : 1 ≤ waitLength K b := by have := wait_large K b; omega
  have he := (rate_small hm hd).1
  exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ =>
    hits_nn ht e (insideSet_nn _) dir g x _)

theorem Selected.free_overlap (s : Selected ht e p α ε H C u L b₀ w R)
    (hn : N < R) (dir : Bool) (v : V)
    (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hb : 0 ≤ B)
    (hk : SufficientWait p.radius (freeRate α) B K) (hl : shortEnd u+2 ≤ K) :
    freePay ht e p w dir N v (wordExp ht e p (softHits (walkMetric ht e p w) ω U₀ z₁)
      (overlapRate p.radius K ω B)) ≤ 12 :=
  s.free_mix hn dir v (shellLimit (walkMetric ht e p w)) (fun b =>
    sideTest ht e p (waitLength K b) (insideSet (neighborhood (walkMetric ht e p w) U₀ z₁ b)) dir N)
    (fun g _ hx => hv.word_mix (walk_light _ _ _ _) (walk_symm _ _ _ _) hω hω' hb hk.1 ht e dir g hx)
    fun b => (s.free_budget dir hn hv hb hk hl b).side s hn v

end LinearCycles.Pieces
end
