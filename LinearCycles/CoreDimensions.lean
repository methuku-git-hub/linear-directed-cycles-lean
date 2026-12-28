module

public import LinearCycles.PenaltyBound

/-! Fit both exposed lengths inside the allowed small fraction of the terminal scale while covering both cuts. -/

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
variable {B v : ℕ}

def firstLength (B R : ℕ) := (cutRoot B R)^300

theorem curved_to_power (hv : 10000 ≤ v) (hi : curved i ≤ 10000*((v^300:ℕ):ℝ)) :
    i ≤ v^400 := by
  have hp : 1 ≤ (v:ℝ) := by exact_mod_cast (by omega : 1 ≤ v)
  have hu : (10000:ℝ) ≤ v := by exact_mod_cast hv
  have hh : (i:ℝ) ≤ (v:ℝ)^400 := by
    rw [← rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < 9/10),
      ← rpow_natCast_mul (by positivity),show (↑(400:ℕ):ℝ)*(9/10) = ↑(360:ℕ) by norm_num,
      rpow_natCast]
    rw [Nat.cast_pow] at hi
    refine hi.trans ?_
    calc
      _ ≤ (v:ℝ)^300*v := by rw [mul_comm]; gcongr
      _ = (v:ℝ)^301 := (pow_succ _ _).symm
      _ ≤ (v:ℝ)^360 := pow_le_pow_right₀ hp (by decide)
  exact_mod_cast hh

theorem outer_power (hv : 2 ≤ v) (hb : 401*10000 ≤ B) (hr : v^B ≤ R)
    (hi : i ≤ v^400) (hj : j ≤ v^400) : ((i+j:ℕ):ℝ) ≤ (R:ℝ)^((1:ℝ)/10000) := by
  have hu : i+j ≤ v^401 := by
    rw [show 401=400+1 from rfl,pow_succ]
    have := Nat.mul_le_mul_left (v^400) hv
    omega
  have hn : ((v:ℝ)^401)^10000 ≤ (R:ℝ) := by
    rw [← pow_mul]
    exact_mod_cast (pow_le_pow_right₀ (by omega : 1 ≤ v) hb).trans hr
  refine le_trans (by exact_mod_cast hu : ((i+j:ℕ):ℝ) ≤ (v:ℝ)^401) ?_
  refine le_trans ?_ (rpow_le_rpow (by positivity) hn (by norm_num : (0:ℝ) ≤ 1/10000))
  rw [← rpow_natCast_mul (by positivity),show (↑(10000:ℕ):ℝ)*(1/10000) = 1 by norm_num,rpow_one]

theorem first_fits (hv : 10000 ≤ v) (hb : 401*10000 ≤ B) (hr : v^B ≤ R) :
    0 < v^300 ∧ v^300 + v^300 < R ∧ (powers v).left < v^300 ∧ (powers v).right < v^300 := by
  have hp : 1 < v := by omega
  have hh : v^301 ≤ R := (pow_le_pow_right₀ hp.le (by omega : 301 ≤ B)).trans hr
  rw [show 301 = 300+1 from rfl,pow_succ] at hh
  have he := (Nat.mul_le_mul_left (v^300) hv).trans hh
  have hn : 0 < v^300 := one_le_pow₀ hp.le
  exact ⟨hn,by omega,pow_lt_pow_right₀ hp (by decide : 100 < 300),
    pow_lt_pow_right₀ hp (by decide : 30 < 300)⟩

end LinearCycles.Pieces
end
