module

public import LinearCycles.PairDecay
public import LinearCycles.SlideBlock

/-! Compare the expected number of visits in the whole trajectory to the retained mean. Count only positions strictly after the first piece. Every retained slot has this property. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R) (hc : c.fits R)
    (hl : 0 < l) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hη : 0 ≤ η)
include s hc hl hF hη

theorem Selected.position_bound (hf : (model ht e p w).keptAvg l F ≤ η) (hi : 1 ≤ i)
    (hi' : i+l ≤ R) :
    (cutLaw ht e p R c w).mean (fun z => visit (p := p) F l z.2 i) ≤ 8*(R:ℝ)^(C+1)*η := by
  let D := model ht e p w
  let P := D.terminalLaw R
  let Y := scores (level ht e p R c w) c.incline
  have he := s.part_mean hi (by omega : i < i+l) hi' F fun x => (hF x).1
  dsimp only at he
  rw [Nat.add_sub_cancel_left] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 8*(R:ℝ)^C))
  rw [Law.mean,Fintype.sum_prod_type]
  refine le_trans (b := ∑ _ : Fin (c.left+1), 8*(R:ℝ)^C*η) (sum_le_sum fun j _ => ?_) ?_
  · refine le_trans ?_ hh
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (joint_le P Y c.pos (j,z)) (hF _).1
  have hn : ((c.left+1:ℕ):ℝ) ≤ R := by
    unfold Window.fits at hc
    exact_mod_cast (show c.left+1 ≤ R by omega)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 8*(R:ℝ)^C*η)).trans_eq (by ring)

theorem Selected.whole_count (hl' : l < R)
    (h₁ : (model ht e p w).keptAvg l F ≤ η)
    (h₂ : (model ht e p w).keptAvg l F ≤ η^(localDegree C 1)) :
    (cutLaw ht e p R c w).mean (fun z => ∑ i ∈ Icc 1 (R-l), visit (p := p) F l z.2 i) ≤
      (R:ℝ) * (localFactor C 1 * ((l:ℝ)+1) * η) := by
  have hr := s.pos
  have hn : (Icc 1 (R-l)).card ≤ R := by rw [Nat.card_Icc]; omega
  have hi (i) (h : i ∈ Icc 1 (R-l)) : 1 ≤ i ∧ i+l ≤ R := by
    have := mem_Icc.mp h; omega
  rcases le_total ((R:ℝ)*η^2) 1 with hm|hm
  · have hh := local_direct (l := l) (C := C) (B := 1)
      (show R ≤ R^(2*1) from Nat.le_self_pow (by decide) _) hη le_rfl hm
    rw [Law.sum]
    refine (sum_le_sum fun i h => s.position_bound hc hl hF (pow_nonneg hη _) h₂
      (hi i h).1 (hi i h).2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul (Nat.cast_le.mpr hn)
      (le_trans (by gcongr; exact le_mul_of_one_le_left (by positivity) (by norm_num)) hh)
      (by positivity) (by positivity)
  have hh := local_shifted (l := l) (C := C) (B := 1) hr hr (t := R) (by simp) hη le_rfl hm
  have hu := s.cut_count hc hl hl' hF hη h₁ (fun _ => Icc 1 (R-l)) (fun _ => hn) (fun _ => hi)
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg R)))
  unfold localCost
  rw [mul_add (R:ℝ),mul_div_cancel₀ _ (by positivity : (R:ℝ) ≠ 0)]
  linarith

end LinearCycles.Pieces
end
