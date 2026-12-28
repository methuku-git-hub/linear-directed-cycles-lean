module

public import LinearCycles.MetricShell

/-! The pointwise price decaying with metric distance sums to a uniform charge over a target with linear local counts. The last shell is chosen using only the size of the target. -/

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

def shellFactor (δ B : ℝ) := (B+1)*(3+decayCost δ)

theorem decayCost_pos (hd : 0 < δ) : 0 < decayCost δ := by unfold decayCost; positivity

theorem shellFactor_nn (hd : 0 < δ) (hb : 0 ≤ B) : 0 ≤ shellFactor δ B := by
  have := decayCost_pos hd
  unfold shellFactor
  positivity

theorem ShellCount.level (h : ShellCount W S B) (δ : ℝ) (v : V) (i : ℕ) :
    ∑ x ∈ S, shellCost W δ v x i ≤ B * (((i:ℝ)+1)*decay δ i) := by
  unfold shellCost
  rw [← sum_filter,show S.filter (fun x => x ∈ near W v ((i:ℝ)+1)) =
      S ∩ near W v ((i:ℝ)+1) by ext; simp,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h v _ (by simp)) (decay_pos _ _).le

theorem ShellCount.sum (h : ShellCount W S B) (hw : Light W) (hd : 0 < δ)
    (hb : 0 ≤ B) (hc : 0 ≤ c₀) (v : V)
    (hf : ∀ x ∈ S, ∀ i : ℕ, best W v x ≤ exp (-(i:ℝ)) → f x ≤ c₀ * decay δ i) :
    ∑ x ∈ S, f x ≤ c₀ * shellFactor δ B := by
  let n := S.card+1
  have hn : 1 ≤ n := Nat.succ_pos _
  refine (sum_le_sum fun x hx => shell_majorant hw hc (hf x hx) hn).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_comm,sum_const,nsmul_eq_mul]
  have hh := sum_le_sum (s := Finset.range n) fun i _ => h.level δ v i
  rw [← Finset.mul_sum] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (decay_sum hd n) hb)
  have he : (S.card:ℝ)*decay δ n ≤ 3+decayCost δ := by
    refine le_trans ?_ (decay_sum hd (n+1))
    refine le_trans ?_ (single_le_sum (f := fun i : ℕ => ((i:ℝ)+1)*decay δ i)
      (fun _ _ => mul_nonneg (by positivity) (decay_pos _ _).le) (mem_range.mpr (Nat.lt_succ_self n)))
    exact mul_le_mul_of_nonneg_right (by unfold n; push_cast; linarith) (decay_pos _ _).le
  unfold shellFactor
  linarith only [mul_le_mul_of_nonneg_left hu hc,mul_le_mul_of_nonneg_left he hc]

end LinearCycles.Pieces
end
