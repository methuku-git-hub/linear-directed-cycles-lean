module

public import LinearCycles.SlotEdges
public import LinearCycles.LocalSample

/-! Each edge has a witness whose length it pays for. The whole ball
of integral radius t then lies within t times the piece range. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Geometry
open DirectedCycles Finset Real
open scoped Classical

variable {V : Type} {X : Digraph V} {K L : Kernel V} {x y z : V} {p q : ℝ}

open Kernel
variable [Fintype V] {I : Type} [Fintype I] {U : I → Kernel V} {g : I → ℕ} {c : I → ℝ}
variable {M : ℕ}
variable (hc : Cheap c g) (hu : ∀ i, Stochastic X (U i))
    (hr : ∀ i a b, U i a b ≠ 0 → ReachWithin (undirected X) (g i*M) a b)
include hc hu hr

theorem edge_range (hne : edge c U x y ≠ 0) :
    ∃ t : ℕ, ReachWithin (undirected X) (t*M) x y ∧ edge c U x y ≤ exp (-(t:ℝ)) := by
  let d (i : I) := c i * exp (g i)
  have hd (i) : 0 ≤ d i := mul_nonneg (hc.1 _) (exp_pos _).le
  have hs : edge d U x y ≤ 1/2 := by
    refine le_trans (single_le_sum (s := univ) (f := edge d U x) (fun b _ => ?_) (mem_univ y)) ?_
    · exact sum_nonneg fun i _ => mul_nonneg (hd i)
        (add_nonneg ((hu i).nonneg _ _) ((hu i).nonneg _ _))
    rw [edge_mass hu]
    simpa only [mul_assoc,d] using hc.2
  by_contra! hn
  have hx : 0 < edge c U x y := (edge_nonneg hc hu x y).lt_of_ne hne.symm
  have hh : edge c U x y ≤ edge c U x y * edge d U x y := by
    conv_rhs => rhs; unfold edge
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : ReachWithin (undirected X) (g i * M) x y
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (add_nonneg ((hu i).nonneg _ _) ((hu i).nonneg _ _))
      have he := hn (g i) h
      rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _)] at he
      unfold d
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (hc.1 _) he.le
    have ha : U i x y = 0 := Classical.byContradiction fun h' => h (hr i x y h')
    have hb : U i y x = 0 := Classical.byContradiction fun h' => h (reverse_underlying (hr i y x h'))
    simp [ha,hb]
  nlinarith

theorem route_range (h : Route (edge c U) x y p) (hp : p ≠ 0) :
    ∃ t : ℕ, ReachWithin (undirected X) (t*M) x y ∧ p ≤ exp (-(t:ℝ)) := by
  induction h with
  | nil => exact ⟨0,.refl _ _,by simp⟩
  | @step a b z q _ ih =>
    obtain ⟨r,hr',h₁⟩ := edge_range hc hu hr (left_ne_zero_of_mul hp)
    obtain ⟨t,ht,h₂⟩ := ih (right_ne_zero_of_mul hp)
    refine ⟨r+t,by rw [add_mul]; exact hr'.trans ht,?_⟩
    rw [Nat.cast_add,neg_add,exp_add]
    exact (mul_le_mul_of_nonneg_left h₂ (edge_nonneg hc hu _ _)).trans
      (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)

theorem near_reach {t : ℕ} (h : exp (-(t:ℝ)) ≤ best (edge c U) x y) :
    ReachWithin (undirected X) (t*M) x y := by
  by_contra hn
  have hh : best (edge c U) x y ≤ exp (-((t:ℝ)+1)) := by
    apply best_le
    intro p hp
    by_cases he : p = 0
    · rw [he]; exact (exp_pos _).le
    obtain ⟨r,hr',hh⟩ := route_range hc hu hr hp he
    have hl : t < r := lt_of_not_ge fun h' => hn (hr'.mono (Nat.mul_le_mul_right _ h'))
    have hx : (t:ℝ)+1 ≤ r := by exact_mod_cast hl
    exact hh.trans (exp_le_exp.mpr (neg_le_neg hx))
  linarith [exp_le_exp.mp (h.trans hh)]

end LinearCycles.Geometry
end
