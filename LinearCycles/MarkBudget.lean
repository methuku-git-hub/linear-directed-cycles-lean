module

public import LinearCycles.MarkPrice

/-! Numerical cost of the union over offsets. The tag exponent can pay for the power loss in the local estimates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}
variable {P : Law T} {G : T → List (Letters X p)} {D : Model (Letters X p) V}
variable {side : Bool}
variable {J : p.sizes} {y z' r' : List (Letters X p)} {m₀ : ℕ}

theorem mark_rate (hb : 21*localDegree C B ≤ b) (hq : 1 ≤ m₀) :
    4/(m₀:ℝ)^b ≤ 4/(m₀:ℝ)^21 ∧
    4/(m₀:ℝ)^b ≤ (4/(m₀:ℝ)^21)^(localDegree C B) := by
  have hh : 1 ≤ localDegree C B := by unfold localDegree; omega
  have hp : (1:ℝ) ≤ m₀ := by exact_mod_cast hq
  have hu : 0 < (m₀:ℝ) := by linarith
  constructor
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hp (by omega))
  rw [div_pow,← pow_mul]
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity)
    (pow_le_pow_right₀ hp hb)).trans ?_
  exact div_le_div_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

theorem mark_total (C B R : ℕ) (hq : 1 ≤ m₀) :
    ∑ l ∈ markRange R m₀, 2*probeCost C B l (4/(m₀:ℝ)^21) ≤
      96 * localFactor C B * (1/(m₀:ℝ)^1) := by
  have hp : (1:ℝ) ≤ m₀ := by exact_mod_cast hq
  have hu : 0 < (m₀:ℝ) := by linarith
  have hh : (1:ℝ) ≤ (m₀:ℝ)^10 := one_le_pow₀ hp
  have hf : 0 ≤ localFactor C B := by linarith [factor_big C B]
  calc
    _ ≤ ∑ _ ∈ markRange R m₀, 2*(localFactor C B * (4*(m₀:ℝ)^10)*(4/(m₀:ℝ)^21)) := by
      apply sum_le_sum
      intro l hl
      have hx : (l:ℝ) ≤ (m₀:ℝ)^10+2 := by
        exact_mod_cast le_trans (mem_Icc.mp hl).2 (min_le_left _ _)
      unfold probeCost
      gcongr
      linarith
    _ ≤ 3*(m₀:ℝ)^10*(2*(localFactor C B*(4*(m₀:ℝ)^10)*(4/(m₀:ℝ)^21))) := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc : (↑(markRange R m₀).card:ℝ) ≤ (m₀:ℝ)^10+2 := by
        unfold markRange
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : min (m₀^10+2) (R-1) + 1 - 1 ≤ m₀^10+2)
      linarith
    _ = _ := by field_simp; ring

end LinearCycles.Pieces
end
