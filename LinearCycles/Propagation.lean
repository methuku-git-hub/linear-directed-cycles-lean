module

public import LinearCycles.TwoTests

/-! Unnormalized propagation along successive raw lazy and ball steps.
Forward tests control each row. Reverse tests control each column. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}

open Kernel Subdivision
variable {V : Type} [Fintype V] {X : Digraph V} {J B' : Kernel V} {u : ℕ}
  {f : ℕ → Observation V → ℝ} {h : V → ℝ}

def following (f : ℕ → Observation V → ℝ) := fun k => f (k+1)

def propagate (J B : Kernel V) (z : V) (h : V → ℝ) :
    ℕ → (ℕ → Observation V → ℝ) → V → ℝ
  | 0, _ => h
  | u+1, f => fun x => ∑ v, J x v * f 0 (x,v,z) *
      ∑ y, B v y * propagate J B z h u (following f) y

variable (hj : Stochastic X J) (hb : Stochastic X B')
include hj hb

theorem propagate_nonneg (hh : ∀ v, 0 ≤ h v) (hn : ∀ k < u, ∀ a, 0 ≤ f k a)
    (z x : V) : 0 ≤ propagate J B' z h u f x := by
  induction u generalizing x f with
  | zero => exact hh _
  | succ u ih =>
    rw [propagate]
    exact sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hj.nonneg _ _) (hn _ (by omega) _))
      (sum_nonneg fun y _ => mul_nonneg (hb.nonneg _ _)
        (ih (f := following f) (fun k hk => hn (k+1) (by omega)) _))

theorem forward_row (hf : ForwardTest J u f) (z x : V) :
    propagate J B' z (fun _ => 1) u f x ≤ 1 := by
  induction u generalizing x f with
  | zero => exact le_rfl
  | succ u ih =>
    have ht : ForwardTest J u (following f) := fun k hk => hf (k+1) (by omega)
    obtain ⟨hn,hs⟩ := hf 0 (by omega)
    rw [propagate]
    refine le_trans (sum_le_sum fun v _ => ?_) (hs x z)
    refine mul_le_of_le_one_right (mul_nonneg (hj.nonneg _ _) (hn _)) ?_
    exact (sum_le_sum fun y _ => mul_le_of_le_one_right (hb.nonneg _ _)
      (ih ht y)).trans_eq (hb.row _)

theorem reverse_sum (hf : ReverseTest J u f) (hh : ∀ x, 0 ≤ h x) (z : V) :
    ∑ x, propagate J B' z h u f x ≤ ∑ x, h x := by
  induction u generalizing f with
  | zero => exact le_rfl
  | succ u ih =>
    have ht : ReverseTest J u (following f) := fun k hk => hf (k+1) (by omega)
    let H := propagate J B' z h u (following f)
    have hn (x) : 0 ≤ H x := propagate_nonneg hj hb hh (fun k hk => (ht k hk).1) z x
    have he (v) : 0 ≤ ∑ y, B' v y * H y :=
      sum_nonneg fun _ _ => mul_nonneg (hb.nonneg _ _) (hn _)
    simp only [propagate]
    rw [sum_comm]
    refine le_trans (b := ∑ v, ∑ y, B' v y * H y) (sum_le_sum fun v _ => ?_) ?_
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (he _) ((hf 0 (by omega)).2 v z)
    rw [sum_comm]
    simp_rw [← Finset.sum_mul,hb.col,one_mul]
    exact ih ht

end LinearCycles.Info
end
