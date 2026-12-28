module

public import LinearCycles.References
public import LinearCycles.ChainCost

/-! The forward and reverse ratios have conditional mean at most one.
Zero-probability histories are included. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}
open Kernel Subdivision
variable {V : Type} [Fintype V] [Nonempty V] {X : Digraph V}
  {J K L : Kernel V} {w : Edge X → ℝ}

omit [Nonempty V] in
theorem ratio_control (f q w : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (he : ∀ v, q v = w v * ∑ z, f z) : ∑ v, w v * (f v / q v) ≤ 1 := by
  have hn := sum_nonneg (s := univ) fun v _ => hf v
  calc
    _ ≤ ∑ v, f v / ∑ z, f z := by
      refine sum_le_sum fun v _ => ?_
      by_cases h : w v = 0
      · rw [h,zero_mul]; exact div_nonneg (hf _) hn
      rw [he,← mul_div_assoc,mul_div_mul_left _ _ h]
    _ ≤ 1 := by rw [← sum_div]; exact div_self_le_one _

structure Snapshot (P : Law (Observation V)) (J K L : Kernel V) : Prop where
  valid : ∀ a b z, P.mass (a,b,z) ≠ 0 → J a b ≠ 0
  before : ∀ a z, ∑ b, P.mass (a,b,z) = K a z / Fintype.card V
  after : ∀ b z, ∑ a, P.mass (a,b,z) = L b z / Fintype.card V

variable {P : Law (Observation V)}

omit [Nonempty V] in
theorem Snapshot.before_pos (h : Snapshot P J K L) (a b z : V) (he : P.mass (a,b,z) ≠ 0) :
    K a z ≠ 0 := by
  have hs := (single_le_sum (f := fun b => P.mass (a,b,z)) (fun _ _ => P.nonneg _) (mem_univ b))
  rw [h.before] at hs
  intro hn
  rw [hn,zero_div] at hs
  exact he (le_antisymm hs (P.nonneg _))

omit [Nonempty V] in
theorem Snapshot.after_pos (h : Snapshot P J K L) (a b z : V) (he : P.mass (a,b,z) ≠ 0) :
    L b z ≠ 0 := by
  have hs := (single_le_sum (f := fun a => P.mass (a,b,z)) (fun _ _ => P.nonneg _) (mem_univ a))
  rw [h.after] at hs
  intro hn
  rw [hn,zero_div] at hs
  exact he (le_antisymm hs (P.nonneg _))

theorem Snapshot.forward (h : Snapshot P J K L) (j : Stochastic X J) (k : Stochastic X K) :
    AC P.mass (first j k).mass := fun ⟨a,b,z⟩ he =>
  div_ne_zero (mul_ne_zero (h.valid a b z he) (h.before_pos a b z he)) (by positivity)

theorem Snapshot.backward (h : Snapshot P J K L) (j : Stochastic X J) (l : Stochastic X L) :
    AC P.mass (second j l).mass := fun ⟨a,b,z⟩ he =>
  div_ne_zero (mul_ne_zero (h.valid a b z he) (h.after_pos a b z he)) (by positivity)

theorem Snapshot.fwd (h : Snapshot P J K L) (j : Stochastic X J) (k : Stochastic X K)
    (a z : V) :
    ∑ b, J a b * (P.mass (a,b,z) / (first j k).mass (a,b,z)) ≤ 1 := by
  refine ratio_control _ _ _ (fun _ => P.nonneg _) ?_
  intro b
  simp [first,refLaw,h.before,mul_div_assoc]

theorem Snapshot.rev (h : Snapshot P J K L) (j : Stochastic X J) (l : Stochastic X L)
    (b z : V) :
    ∑ a, J a b * (P.mass (a,b,z) / (second j l).mass (a,b,z)) ≤ 1 := by
  refine ratio_control _ _ _ (fun _ => P.nonneg _) ?_
  intro a
  simp [second,refLaw,h.after,mul_div_assoc]

end LinearCycles.Info
end
