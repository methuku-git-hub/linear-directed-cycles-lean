module

public import LinearCycles.WitnessRate

/-! Sum over all possible witness positions. Any deletion of slots, even one chosen from the outcome, is allowed. An empty selection contributes zero. -/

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
variable {a₁ : Place p} {z₀' : TransCut X p R c}

def rootedExp (ht : VertexTransitive X) (e : V) (f : V → ℝ) (t : ℝ) (v : V)
    (U : Finset (Place p)) (o : TransCut X p R c) :=
  if ∃ a ∈ U, stationSlots ht e o a = v then
    exp (t * ∑ a ∈ U, f (stationSlots ht e o a)) else 0

omit [Fintype V] in
theorem rooted_le (ht : VertexTransitive X) (e : V) (hf : ∀ v, 0 ≤ f v)
    (ht' : 0 ≤ t) (v : V) {U : Finset (Place p)} (hu : U ⊆ coreSlots p R 1 0)
    (o : TransCut X p R c) :
    rootedExp ht e f t v U o ≤ ∑ a ∈ coreSlots p R 1 0, labeledExp ht e f t v a o := by
  have hn (a : Place p) (_ : a ∈ coreSlots p R 1 0) : 0 ≤ labeledExp ht e f t v a o :=
    witness_nn _ _ _ _ _ _ _ _ _ _
  unfold rootedExp
  split
  next h =>
    obtain ⟨a,ha,he⟩ := h
    refine le_trans ?_ (single_le_sum hn (hu ha))
    change recording ht e p o.1 (List.ofFn o.2.2) a.1 a.2 = v at he
    rw [labeledExp,witnessTest,he,atVertex,ite_eq_left rfl,mul_one,wordExp,
      ← full_slots _ _ _ _ (List.length_ofFn (f := o.2.2))]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht'
    have hs : U ⊆ coreSlots p R 0 0 := hu.trans (by
      intro z hz
      obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,(mem_Ico.mp hz₁).2⟩,hz₂⟩)
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hf _
  exact sum_nonneg hn

theorem witness_count (p : Plan) (hr : 4*(p.radius+3)^2 ≤ R) :
    ((coreSlots p R 1 0).card:ℝ) * (2 * √(R:ℝ)) ≤ (R:ℝ)^2 := by
  have hp : 2*((p.radius+3:ℕ):ℝ) ≤ √(R:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    norm_num
    exact_mod_cast hr
  have hc : ((coreSlots p R 1 0).card:ℝ) ≤ (R:ℝ)*((p.radius+3:ℕ):ℝ) := by
    rw [coreSlots,card_product,card_univ,Fintype.card_fin,Nat.card_Ico,Nat.sub_zero,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * √(R:ℝ))).trans ?_
  have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ (R:ℝ)*√(R:ℝ) by positivity)
  have he := congrArg ((R:ℝ) * ·) (Real.sq_sqrt (Nat.cast_nonneg R))
  linarith only [he,hh]

theorem WitnessControl.sum (s : Selected ht e p α ε H C u L b₀ w R)
    (h : WitnessControl ht e p w R f t) (hc : c.left < R)
    (hf : ∀ v, 0 ≤ f v) (ht' : 0 ≤ t)
    (hr : 4*(p.radius+3)^2 ≤ R) (v : V)
    (Y : TransCut X p R c → Finset (Place p)) (hy : ∀ o, Y o ⊆ coreSlots p R 1 0) :
    Fintype.card V * (stationLaw ht e p R c w).mean
      (fun o => rootedExp ht e f (stationRate t C) v (Y o) o) ≤ (R:ℝ)^2 := by
  let P := stationLaw ht e p R c w
  have hu : 0 ≤ stationRate t C := div_nonneg ht' (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (P.mono fun o => rooted_le ht e hf hu v (hy o) o)
    (Nat.cast_nonneg _)).trans ?_
  rw [Law.sum,Finset.mul_sum]
  have hh (a : Place p) (ha : a ∈ coreSlots p R 1 0) :
      Fintype.card V * P.mean (labeledExp ht e f (stationRate t C) v a) ≤ 2 * √(R:ℝ) := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_product.mp ha).1
    exact h.small s hc v a h₁ (by simpa using h₂)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact witness_count p hr

end LinearCycles.Pieces
end
