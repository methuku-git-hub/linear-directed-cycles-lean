module

public import LinearCycles.Neighborhoods
public import LinearCycles.DecaySum

/-! Finite shell decomposition. A final remainder handles targets arbitrarily far away, including those with zero route weight. -/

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
variable {v' : V}

def shellCost (W : Kernel V) (δ : ℝ) (v x : V) (i : ℕ) :=
  if x ∈ near W v ((i:ℝ)+1) then decay δ i else 0

theorem shell_nn (W : Kernel V) (δ : ℝ) (v x : V) (i : ℕ) : 0 ≤ shellCost W δ v x i := by
  unfold shellCost
  split
  · exact (decay_pos _ _).le
  exact le_rfl

variable (hw : Light W) (ha : 0 ≤ B)
    (hf : ∀ i : ℕ, best W v v' ≤ exp (-(i:ℝ)) → t ≤ B * decay δ i)
include hw ha hf

theorem shell_in (hn : v' ∈ near W v n) :
    t ≤ B * ∑ i ∈ Finset.range n, shellCost W δ v v' i + B * decay δ 0 * (if n = 0 then 1 else 0) := by
  induction n with
  | zero =>
    simpa using hf 0 (by simpa using hw.one v v')
  | succ n ih =>
    rw [sum_range_succ,ite_eq_right (Nat.succ_ne_zero _),mul_zero,add_zero,mul_add]
    have hh : shellCost W δ v v' n = decay δ n := by
      rw [shellCost,ite_eq_left (by simpa only [Nat.cast_succ] using hn)]
    rw [hh]
    by_cases he : v' ∈ near W v n
    · have hu := ih he
      cases n with
      | zero => simpa using hu
      | succ n =>
        simp only [Nat.succ_ne_zero,ite_false,mul_zero,add_zero] at hu
        exact hu.trans (le_add_of_nonneg_right (mul_nonneg ha (decay_pos _ _).le))
    have hl : best W v v' ≤ exp (-(n:ℝ)) :=
      le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_univ _,h.le⟩)
    exact (hf _ hl).trans (le_add_of_nonneg_left (mul_nonneg ha (sum_nonneg fun _ _ => shell_nn _ _ _ _ _)))

theorem shell_majorant (hn : 1 ≤ n) :
    t ≤ B * (∑ i ∈ Finset.range n, shellCost W δ v v' i) + B * decay δ n := by
  by_cases he : v' ∈ near W v n
  · have hh := shell_in hw ha hf he
    rw [ite_eq_right (by omega : n ≠ 0),mul_zero,add_zero] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg ha (decay_pos _ _).le))
  have hl : best W v v' ≤ exp (-(n:ℝ)) :=
    le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_univ _,h.le⟩)
  exact (hf _ hl).trans (le_add_of_nonneg_left (mul_nonneg ha (sum_nonneg fun _ _ => shell_nn _ _ _ _ _)))

end LinearCycles.Pieces
end
