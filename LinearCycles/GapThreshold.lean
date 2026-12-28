module

public import LinearCycles.CoreBudget

/-! One square threshold works for all radii and all horizons. Its coefficient only uses the number of slots, the decay exponent and the comparison ball bound. -/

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

def waitLength (K b : ℕ) := (K*(b+1))^2
def basePrice (r : ℕ) (δ B : ℝ) := 2*gapPrefix r δ (2*B)*decayCost (δ/2)
def SufficientWait (r : ℕ) (δ B : ℝ) (K : ℕ) :=
  2 ≤ K ∧ basePrice r δ B + 2 ≤ δ/2 * (K:ℝ)

theorem sufficient_wait (r : ℕ) (hd : 0 < δ) (B : ℝ) (m : ℕ) :
    ∃ K, m ≤ K ∧ SufficientWait r δ B K := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((basePrice r δ B + 2)/(δ/2))
  refine ⟨max m (max 2 k),le_max_left _ _,le_trans (le_max_left _ _) (le_max_right _ _),?_⟩
  exact (div_le_iff₀' (by positivity : 0 < δ/2)).mp
    (hk.le.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))))

theorem wait_large (K b : ℕ) : K ≤ waitLength K b := by
  have he : K ≤ K*(b+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  exact he.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem gapPrefix_larger (r : ℕ) (hd : 0 < δ) (B : ℝ) (hσ : 0 ≤ σ) :
    gapPrefix r δ (2*B*exp (2*σ)) ≤ gapPrefix r δ (2*B) * exp (2*σ) := by
  have hp := pointCost_pos r
  have he := decayCost_pos hd
  unfold gapPrefix shellFactor
  rw [mul_assoc _ (_ * _) (exp _),mul_assoc _ (_ * _) (exp _),mul_right_comm _ (3+_) (exp _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add_right (one_le_exp (by positivity)) _

theorem wait_exponent (hd : 0 < δ) (hb : 0 ≤ B) (hk : SufficientWait r δ B K)
    (hj : waitLength K b ≤ j) :
    basePrice r δ B + 2*(b:ℝ) ≤ δ/2 * curved j := by
  have hh : 1 ≤ j := by have := hk.1.trans ((wait_large K b).trans hj); omega
  have hp : 0 ≤ basePrice r δ B :=
    mul_nonneg (mul_nonneg (by norm_num) (gapPrefix_nn _ hd (by positivity)))
      (decayCost_pos (by positivity)).le
  have hs : (K:ℝ)*((b:ℝ)+1) ≤ √(j:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.trans (sqrt_curved hh)) (by positivity))
  nlinarith only [mul_nonneg hp (Nat.cast_nonneg b : 0 ≤ (b:ℝ)),
    mul_le_mul_of_nonneg_right hk.2 (by positivity : (0:ℝ) ≤ (b:ℝ)+1)]

theorem wait_discount (hd : 0 < δ) (hb : 0 ≤ B) (hk : SufficientWait r δ B K)
    (hj : waitLength K b ≤ j) :
    gapPrefix r δ (2*B*exp (2*b)) * decay (δ/2) j * decayCost (δ/2) ≤ 1/2 := by
  have he := wait_exponent hd hb hk hj
  have hp := decayCost_pos (by positivity : 0 < δ/2)
  have hu := gapPrefix_larger r hd B (Nat.cast_nonneg b)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (decay_pos _ _).le) hp.le).trans ?_
  have hs := mul_le_mul_of_nonneg_right (le_trans (by linarith : basePrice r δ B ≤
    basePrice r δ B + 1) (add_one_le_exp _)) (exp_pos (2*(b:ℝ))).le
  rw [← exp_add] at hs
  have ht := hs.trans (exp_le_exp.mpr he)
  rw [decay,exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  unfold basePrice at ht
  linarith only [ht]

end LinearCycles.Pieces
end
