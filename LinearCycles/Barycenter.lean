module

public import LinearCycles.Sperner
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Coordinatewise estimates for list averages, allowing repetitions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

variable {l s t : List (I → ℝ)} {i : I} {b d : ℝ}

def total : List (I → ℝ) → I → ℝ
  | [],_ => 0
  | a::t,i => a i + total t i

def center (t : List (I → ℝ)) (i : I) := total t i / t.length

def Narrow (l : List (I → ℝ)) (d : ℝ) :=
  ∀ a ∈ l, ∀ b ∈ l, ∀ i, |a i - b i| ≤ d

theorem total_sub (h : s.Sublist l) (hb : ∀ a ∈ l, |a i - b| ≤ d) :
    |(total l i - l.length*b) - (total s i - s.length*b)| ≤
      ((l.length:ℝ) - s.length) * d := by
  induction h with
  | slnil => simp [total]
  | @cons l s a h ih =>
    have hh := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    rw [total,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans
      ((add_le_add (hb a List.mem_cons_self) hh).trans (le_of_eq ?_))) <;> ring
  | @cons_cons l s a h ih =>
    have hh := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    simp only [total,List.length_cons,Nat.cast_add,Nat.cast_one]
    convert hh using 2 <;> ring

theorem avg_eq (h : l ≠ []) (i : I) : l.length * center l i = total l i := by
  rw [center,mul_div_cancel₀]
  exact (Nat.cast_pos.mpr (List.length_pos_iff.mpr h)).ne'

theorem center_bound (h : l ≠ []) (hb : ∀ a ∈ l, |a i - b| ≤ d) :
    |center l i - b| ≤ d := by
  have hp : 0 < (l.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr h)
  have he := total_sub (List.nil_sublist _) hb
  simp only [total,List.length_nil,Nat.cast_zero,zero_mul,sub_zero] at he
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,avg_eq h]
  exact he

theorem center_close (h : s.Sublist l) (hs : s ≠ []) (hl : l ≠ []) (hd : Narrow l d)
    (hp : 0 ≤ d) (i : I) :
    |center s i - center l i| ≤ (1-1/(l.length:ℝ))*d := by
  have h₁ : 0 < (l.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hl)
  have h₂ : (1:ℝ) ≤ s.length := by exact_mod_cast List.length_pos_iff.mpr hs
  have he := total_sub h (i := i) (b := center s i) (d := d) (by
    intro a ha
    rw [abs_sub_comm]
    exact center_bound hs fun b hb => hd b (h.subset hb) a ha i)
  rw [avg_eq hs,sub_self,sub_zero] at he
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ h₁
  rw [← abs_of_pos h₁,← abs_mul,abs_of_pos h₁,mul_sub,avg_eq hl,
    ← mul_assoc,mul_sub,mul_one,mul_one_div_cancel h₁.ne']
  exact he.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h₂ _) hp)

end LinearCycles.Subdivision
end
