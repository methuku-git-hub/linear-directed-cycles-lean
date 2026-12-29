module

public import LinearCycles.TakenCount
public import LinearCycles.TakenSupport
public import LinearCycles.PointFamily

/-! A single local event controls all sampled incoming and outgoing arcs at a vertex, including vertices outside the center set. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable {r : ℕ} {D τ m : ℝ} {T₀ : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {x y : Draw X A}
variable (h : Frame X r K D τ m T₀ E Z) (a₀ : Rates p (joint T₀ Z o))
variable (j : V → Arc V) (hj : Function.Injective j)
variable {ℓ : ℝ}

def crowded (Z : Finset V) (d : ℝ) (v : V) (x : Draw X A) :=
  (5*d < ∑ k ∈ Z, taken x (v,k)) ∨ (5*d < ∑ k ∈ Z, taken x (k,v))

omit [Fintype V] [Fintype A] in
theorem uncrowded {m : ℝ} (ha : ∀ v, ¬crowded Z m v x) : sparse Z m x :=
  fun v => ⟨le_of_not_gt fun h => ha v (.inl h),le_of_not_gt fun h => ha v (.inr h)⟩

theorem degree_allowance (s : ListScale k p m ℓ) :
    8*exp (-(2*(p*m)/50000)) ≤ exp (-(8*ℓ)) := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast s.rank
  have hl := s.big
  have h₂ : 1 ≤ 10^12*ℓ := by linarith
  have h₃ : 1 ≤ (k:ℝ)^2 := one_le_pow₀ h₁
  have h₄ : 0 ≤ 8*ℓ+4 := by linarith
  have h₅ : 50000*(8*ℓ+4) ≤ p*m :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) h₃) h₄).trans
      ((le_mul_of_one_le_left (by positivity) h₂).trans s.enough)
  refine (mul_le_mul_of_nonneg_right (show 8 ≤ exp 7 by linarith [add_one_le_exp 7])
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

include h

theorem crowded_tail (s : ListScale k p m ℓ) (v : V) :
    (independent (sample P a₀)).prob (crowded Z (p*m) v) ≤ exp (-(8*ℓ)) := by
  obtain ⟨ha,hb⟩ := frame_totals h o v
  have hf := full_tail P a₀ (fun k => (v,k)) (fun _ _ e => congrArg Prod.snd e) h.hb ha
  have hg := full_tail P a₀ (fun k => (k,v)) (fun _ _ e => congrArg Prod.fst e) h.hb hb
  exact ((independent (sample P a₀)).prob_union _ _).trans
    ((add_le_add hf hg).trans ((le_of_eq (by ring)).trans (degree_allowance s)))

theorem degree_bounds (s : ListScale k p m ℓ)
    (hv : ∀ v, ((around X (100*r) v).card:ℝ) ≤ exp ℓ) :
    (atPoints (crowded Z (p*m))).Bounds (sample P a₀) X r location (6*ℓ) (8*ℓ) := by
  refine point_bounds _ _ (by linarith [s.big]) hv ?_ (crowded_tail P h a₀ s)
  intro v x y hx hy he
  have hh := row_agree P h a₀ hx hy he
  unfold crowded
  rw [sum_congr rfl (fun k _ => (hh k).1),sum_congr rfl (fun k _ => (hh k).2)]

end LinearCycles.Sampling
end
