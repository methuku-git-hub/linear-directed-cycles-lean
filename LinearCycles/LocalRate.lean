module

public import LinearCycles.CutEnds
public import LinearCycles.NestedRoot

/-! Remove the terminal length from the local bounds. Choose between a direct polynomial density estimate and a shifted block estimate according to the size of the isolated event. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {H L b d z m : ℕ} {p : Plan}
variable {l : ℕ} {c d η : ℝ}

def localDegree (C B : ℕ) := 2*(2*B*(C+1))+1
def localFactor (C B : ℕ) : ℝ := 16+8*((C:ℝ)+3)*B

theorem factor_big (C B : ℕ) : 16 ≤ localFactor C B := by
  unfold localFactor
  exact le_add_of_nonneg_right (by positivity)

theorem local_direct (ht : R ≤ t^(2*B)) (hd : 0 ≤ d)
    (he : η ≤ d^(localDegree C B)) (hm : (t:ℝ)*d^2 ≤ 1) :
    8*(R:ℝ)^(C+1)*(2*η) ≤ localFactor C B * ((l:ℝ)+1) * d := by
  have hh : (R:ℝ) ≤ (t:ℝ)^(2*B) := by exact_mod_cast ht
  have hf := factor_big C B
  calc
    _ ≤ 8*((t:ℝ)^(2*B))^(C+1)*(2*d^(localDegree C B)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
        (by positivity : 0 ≤ 8*(R:ℝ)^(C+1))).trans ?_
      gcongr
    _ = 16*(((t:ℝ)*d^2)^(2*B*(C+1)))*d := by
      rw [localDegree,pow_succ d,pow_mul d 2,mul_pow (t:ℝ),← pow_mul]
      ring
    _ ≤ 16*1*d := by gcongr; exact pow_le_one₀ (by positivity) hm
    _ ≤ _ := by gcongr; linarith

theorem local_shifted (hr : 0 < R) (ht : 1 ≤ t) (hu : R < (t+1)^B)
    (hd : 0 ≤ d) (he : η ≤ d) (hm : 1 ≤ (t:ℝ)*d^2) :
    localCost C R l t η ≤ localFactor C B * ((l:ℝ)+1) * d := by
  have hp : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hx : 0 < (t:ℝ) := by linarith
  have hv : √(t:ℝ) ≤ t*d := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hm hx.le]
  have hh := (log_root hr hu ht).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hw : 1 ≤ t*d := (le_sqrt (by norm_num) hx.le |>.mpr (by simpa using hp)).trans hv
  have hg : 0 ≤ ((C:ℝ)+3)*B*d*t := by positivity
  have hi : 0 ≤ (l:ℝ)*d*t := by positivity
  have hj := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*l*((C:ℝ)+3))
  have hk := mul_le_mul_of_nonneg_right he hx.le
  unfold localCost localFactor
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hx]
  linarith only [hw,hg,hi,hj,hk]

end LinearCycles.Pieces
end
