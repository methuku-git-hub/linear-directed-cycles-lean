module

public import LinearCycles.ColorTest
public import LinearCycles.Bands

/-! Simultaneous failure event for a list in the two-color sample.
The ranks of the fixed-scale intersection tests are at most four. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] {Ω : J → Type} [∀ a, Fintype (Ω a)]
  (P : ∀ a, Law (Ω a)) (C : Bool → ∀ a, Ω a → Prop) (M : Finset J)
variable {I : Type} [Fintype I] (U : I → Finset J) (b : I → (∀ j, Ω j) → ℝ)

def member (a : J) : ℝ := if a ∈ M then 1 else 0

def inaccurate (T : ℝ) (d : Bool) (x : ∀ a, Ω a) :=
  T/25 < |((observed (C d) M x).card : ℝ) - expected P (C d) M|

def failure (T : ℝ) (x : ∀ a, Ω a) :=
  (inaccurate P C M T false x ∨ inaccurate P C M T true x) ∨
    risk U b (member M) (T/100) 16 x

def scope := M ∪ neighborhood U U (member M)

omit [Fintype J] in
theorem failure_local (hd : ∀ i, Depends (U i) (b i)) (T : ℝ) (x y : ∀ i, Ω i)
    (he : Agree (scope M U) x y) :
    failure P C M U b T x ↔ failure P C M U b T y := by
  have h : Agree M x y := fun j hj => he _ (mem_union_left _ hj)
  have h' : Agree (neighborhood U U (member M)) x y := fun j hj => he _ (mem_union_right _ hj)
  unfold failure inaccurate
  rw [color_local (C false) M x y h,color_local (C true) M x y h,
    risk_local U U b (member M) hd (T/100) 16 x y h']

theorem member_sum (f : J → ℝ) : (∑ j, member M j * f j) = ∑ j ∈ M, f j := by
  simp [member,ite_mul]

theorem list_prob (hn : ∀ i x, 0 ≤ b i x) (hd : ∀ i, Depends (U i) (b i))
    {T : ℝ} (ht : 0 < T)
    (hμ : ∀ c, expected P (C c) M ≤ T)
    (he : (∑ j ∈ M, through U (fun i => (independent P).mean (b i)) j) ≤ T/1000) :
    (independent P).prob (failure P C M U b T) ≤ 5 * exp (-(T/10000)) := by
  have h₁ : ∀ j, 0 ≤ member M j := by intro j; unfold member; split <;> norm_num
  have h₂ := risk_prob U P U b (member M) hn hd (fun _ _ => id) h₁
    (by positivity : 0 < T/100) (by norm_num : (0:ℝ) < 16) (by rw [member_sum]; linarith)
  have h₃ (d) := concentration P (C d) M ht (hμ d)
  have h₄ : exp (-(T/100 / (2*16))) ≤ exp (-(T/10000)) :=
    exp_le_exp.mpr (by linarith)
  refine ((independent P).prob_union _ _).trans ?_
  exact (add_le_add (((independent P).prob_union _ _).trans
    (add_le_add (h₃ false) (h₃ true))) (h₂.trans h₄)).trans_eq (by ring)

theorem event_bound {T R : ℝ} (hr : 0 ≤ R) (s : ℕ) (hs : 0 < s)
    (he : 20000*(R+5)*s ≤ T) : 5 * exp (-(T/10000)) ≤ exp (-(R+5)*s) := by
  have hx : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hh : 5 ≤ exp (-(R+5)*s + T/10000) := by
    linarith [add_one_le_exp (-(R+5)*s + T/10000),mul_nonneg hr (Nat.cast_nonneg (α := ℝ) s)]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring

end LinearCycles.Allocation
end
