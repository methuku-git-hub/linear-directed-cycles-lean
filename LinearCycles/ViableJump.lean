module

public import LinearCycles.GroupJump
public import LinearCycles.AdaptiveTests

/-! A group needs its individual bound only while some supported continuation still realizes its event. Both sides of the jump are controlled using the supported continuations. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {J : ℕ → ι} {x : ∀ i, Ω i} {c₀ : ℝ} {A : Finset (I × V)}
variable {E : Experiment P V ρ δ N} {Z : Type} {z : ν} {F₀ D₂ J₀ r : ℕ}
variable {d : ℕ}

def possible (P : ∀ i, Law (Ω i)) (S : Finset ι) (x : ∀ i, Ω i) (f : (∀ i, Ω i) → ℝ) :=
  ∃ y, (independent P).mass y ≠ 0 ∧ Agree S x y ∧ f y ≠ 0

theorem possible_after (hx : (independent P).mass x ≠ 0) {a : Ω (J j)}
    (hj : J j ∉ past J j) (ha : (P (J j)).mass a ≠ 0) {f : (∀ i, Ω i) → ℝ}
    (hh : (reveal P (past J (j+1)) (Function.update x (J j) a)).mean f ≠ 0) :
    possible P (past J j) x f := by
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hu := left_ne_zero_of_mul hy
  refine ⟨y,supported_reveal P (supported_update P hx ha) hu,?_,right_ne_zero_of_mul hy⟩
  intro i hi
  have he := reveal_support _ _ _ _ hu i (past_mono J (Nat.le_succ j) hi)
  rwa [Function.update_of_ne (show i ≠ J j from fun e => hj (e ▸ hi))] at he

namespace Collection
variable [Fintype ν] (F : Collection E I ν D K c₀ M)

theorem supported_change (hj : J j ∉ past J j)
    (h : ∀ a, (P (J j)).mass a ≠ 0 → ∑ z ∈ F.affected (J j), (F.tests A).term J z (j+1) (Function.update x (J j) a) ≤ b)
    (a : Ω (J j)) (ha : (P (J j)).mass a ≠ 0) : ∑ z ∈ F.affected (J j), F.change A J j x a z ≤ 2*b := by
  have hold := mean_bound_support (P (J j)) h
  rw [Law.sum] at hold
  have eq (z : ν) : (F.tests A).term J z j x =
      (P (J j)).mean (fun a => (F.tests A).term J z (j+1) (Function.update x (J j) a)) := by
    rw [Tests.term]
    simp only [Tests.term,past_succ]
    exact (test_martingale P _ _ _ _ _ _ hj).symm
  have hbefore : ∑ z ∈ F.affected (J j), (F.tests A).term J z j x ≤ b :=
    le_trans (le_of_eq (sum_congr rfl (fun z _ => eq z))) hold
  have he (z) (_ : z ∈ F.affected (J j)) : F.change A J j x a z ≤
      (F.tests A).term J z (j+1) (Function.update x (J j) a) + (F.tests A).term J z j x := by
    unfold change
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ((F.tests A).nonneg _ _ _ _),
      abs_of_nonneg ((F.tests A).nonneg _ _ _ _)])
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,two_mul]
  exact add_le_add (h a ha) hbefore

namespace Groups
variable {F} [Fintype Z] (G : Groups F Z)

theorem viable_jump (hx : (independent P).mass x ≠ 0) (hd : δ ≤ 1/10) (hj : J j ∉ past J j) (hb : 0 ≤ b)
    (hi : ∀ k ∈ G.usingAt (J j), possible P (past J j) x (G.event k) → G.subtotal J j x A k ≤ b)
    (hl : ∀ a, G.forecast (J j) (past J (j+1)) (Function.update x (J j) a) ≤ L)
    (a : Ω (J j)) (ha : (P (J j)).mass a ≠ 0) :
    ∑ z ∈ F.affected (J j), F.change A J j x a z ≤ 8*b*L := by
  refine (F.supported_change (b := b*(4*L)) hj (fun u hu => ?_) a ha).trans_eq (by ring)
  rw [G.regroup]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hl u) (by norm_num : (0:ℝ) ≤ 4)) hb)
  unfold forecast
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun k hk => (G.after_group hd hj A x u k).trans ?_
  by_cases hc : possible P (past J j) x (G.event k)
  · exact mul_le_mul_of_nonneg_right (hi k hk hc)
      (mul_nonneg (by norm_num) (Law.ge_zero _ (G.nonneg k)))
  have he := not_ne_iff.mp (mt (possible_after (f := G.event k) hx hj hu) hc)
  rw [he,mul_zero,mul_zero,mul_zero]

end Groups
end Collection

end LinearCycles.Guards
end
