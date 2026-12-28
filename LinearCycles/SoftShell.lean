module

public import LinearCycles.SoftDistance

/-! Sum the polynomial majorant against the multiplicity of the comparison slots, then charge one neighborhood indicator at each radius. -/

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

def ballPrice (ω B : ℝ) (b : ℕ) := softCost ω / (b:ℝ)^6 * (B*b)

def pairPrice (W : Kernel V) (ω : ℝ) (x y : V) (b : ℕ) :=
  if y ∈ near W x b then softCost ω / (b:ℝ)^6 else 0

theorem pairPrice_nn (W : Kernel V) (hω : 0 < ω) (x y : V) (b : ℕ) :
    0 ≤ pairPrice W ω x y b := by
  have := softCost_pos hω
  unfold pairPrice
  split <;> positivity

theorem affinity_le (hw : Light W) (hω : 0 < ω) (hω' : ω ≤ 1) (x y : V) :
    affinity W ω x y ≤ ∑ b ∈ Icc 1 (shellLimit W), pairPrice W ω x y b := by
  by_cases h : 0 < best W x y
  · refine le_trans ?_ (single_le_sum (f := pairPrice W ω x y)
      (fun _ _ => pairPrice_nn W hω _ _ _) (shell_mem W x y))
    rw [pairPrice,ite_eq_left (shell_near h)]
    exact shell_affinity hw hω hω' h
  rw [affinity,ite_eq_right h]
  exact sum_nonneg fun _ _ => pairPrice_nn _ hω _ _ _

theorem LinearVisits.pair_sum (hv : LinearVisits W U₀ z₁ B)
    (hs : ∀ x y, best W x y = best W y x) (hω : 0 < ω) (v : V) (hb : 1 ≤ b) :
    ∑ a ∈ U₀, pairPrice W ω (z₁ a) v b ≤
      ballPrice ω B b * insideSet (neighborhood W U₀ z₁ b) v := by
  rw [insideSet_eq]
  unfold pairPrice
  by_cases he : v ∈ neighborhood W U₀ z₁ b
  · have hy (a : I) : v ∈ near W (z₁ a) b ↔ z₁ a ∈ near W v b := by
      simp only [near,mem_filter,mem_univ,true_and,hs (z₁ a) v]
    simp only [hy]
    rw [ite_eq_left he,mul_one,← sum_filter,sum_const,nsmul_eq_mul,mul_comm,ballPrice]
    have := softCost_pos hω
    exact mul_le_mul_of_nonneg_left (hv v _ (by exact_mod_cast hb)) (by positivity)
  rw [ite_eq_right he,mul_zero]
  exact (sum_eq_zero fun a ha => ite_eq_right (fun h => he (mem_biUnion.mpr ⟨a,ha,h⟩))).le

theorem LinearVisits.soft_sum (hv : LinearVisits W U₀ z₁ B)
    (hw : Light W) (hs : ∀ x y, best W x y = best W y x)
    (hω : 0 < ω) (hω' : ω ≤ 1) (v : V) :
    softHits W ω U₀ z₁ v ≤ ∑ b ∈ Icc 1 (shellLimit W),
      ballPrice ω B b * insideSet (neighborhood W U₀ z₁ b) v := by
  refine (sum_le_sum fun a _ => affinity_le hw hω hω' (z₁ a) v).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun _ hb => hv.pair_sum hs hω v (mem_Icc.mp hb).1

end LinearCycles.Pieces
end
