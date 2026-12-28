module

public import LinearCycles.CostChoice
public import LinearCycles.Simultaneous

/-! One sparse draw used in a cut record. A missing draw is distinct
from a draw containing a blank instead of a center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]

abbrev Draw (V : Type) := Option (Option V)

structure Slot (V : Type) [Fintype V] (t : ℝ) where
  B : ℝ
  g : V → ℝ
  bit : Prop
  rate : 0 ≤ t
  nonneg : ∀ j, 0 ≤ g j
  total : (∑ j, g j) ≤ B
  cap : t*B ≤ 1

namespace Slot
variable {t : ℝ} (s : Slot V t)

theorem size : 0 ≤ s.B := (sum_nonneg (fun j _ => s.nonneg j)).trans s.total

def law : Law (Draw V) where
  mass
    | none => 1-t*s.B
    | some none => t*(s.B-∑ j, s.g j)
    | some (some j) => t*s.g j
  nonneg
    | none => sub_nonneg.mpr s.cap
    | some none => mul_nonneg s.rate (sub_nonneg.mpr s.total)
    | some (some j) => mul_nonneg s.rate (s.nonneg j)
  norm := by rw [Fintype.sum_option,Fintype.sum_option]; simp only [← Finset.mul_sum]; ring

theorem law_mean (f : Draw V → ℝ) :
    s.law.mean f = (1-t*s.B)*f none + (t*(s.B-∑ j, s.g j)*f (some none) +
      ∑ j, t*s.g j*f (some (some j))) := by
  rw [mean,Fintype.sum_option,Fintype.sum_option]
  rfl

theorem supported {x : Draw V} (hx : s.law.mass x ≠ 0) (h : x ≠ none) :
    0 < s.B ∧ ∀ j, x = some (some j) → 0 < s.g j := by
  cases x with
  | none => contradiction
  | some y =>
    cases y with
    | none =>
      have he : s.B ≠ ∑ j, s.g j := fun e => hx (by simp [law,e])
      exact ⟨(sum_nonneg fun j _ => s.nonneg j).trans_lt (lt_of_le_of_ne s.total (Ne.symm he)),
        by simp⟩
    | some j =>
      have hh := lt_of_le_of_ne (s.nonneg j) (fun e => hx (by simp [law,← e]))
      exact ⟨hh.trans_le ((single_le_sum (f := s.g) (fun i _ => s.nonneg i)
        (mem_univ _)).trans s.total),by simpa⟩

end Slot

def present : Draw V → ℝ
  | none => 0
  | some _ => 1

def W (w : ℝ) (x : Draw V) := w * present x

def U (u : V → ℝ) : Draw V → ℝ
  | some (some j) => u j
  | _ => 0

def Y (d : Prop) (w : ℝ) (u : V → ℝ) (x : Draw V) :=
  if d then W w x - U u x else U u x

def price (w : ℝ) (u : V → ℝ) (x : Draw V) := W w x + U u x

variable {t : ℝ} (s : Slot V t) (w : ℝ) (u : V → ℝ)

theorem use_cost : s.law.mean present = t*s.B := by
  rw [s.law_mean]
  simp only [present,mul_zero,mul_one,zero_add,← Finset.mul_sum]
  ring

theorem W_mean : s.law.mean (W w) = t*s.B*w := by
  unfold W
  rw [Law.scale,use_cost,mul_comm]

theorem U_mean : s.law.mean (U u) = t * ∑ j, s.g j * u j := by
  rw [s.law_mean]
  simp only [U,mul_zero,zero_add,Finset.mul_sum,mul_assoc]

theorem Y_mean :
    s.law.mean (Y s.bit w u) =
      if s.bit then t*s.B*w - t * ∑ j, s.g j * u j else t * ∑ j, s.g j * u j := by
  unfold Y
  by_cases h : s.bit
  · simp only [h,ite_true,Law.minus,W_mean,U_mean]
  simp only [h,ite_false,U_mean]

theorem price_mean :
    s.law.mean (price w u) = t*s.B*w + t * ∑ j, s.g j * u j := by
  unfold price; rw [Law.plus,W_mean,U_mean]

end LinearCycles.Record
end
