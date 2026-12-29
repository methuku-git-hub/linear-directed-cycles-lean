module

public import LinearCycles.Histories

/-! A family of weighted path tests on a common product space. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

structure Tests (ν : Type) where
  H : ν → ∀ i, Ω i → Prop
  w : ν → ℝ
  f : ν → (∀ i, Ω i) → ℝ
  I : ν → Finset ι
  support : ∀ v, Depends (I v) (f v)
  positive : ∀ v, 0 ≤ w v
  observable : ∀ v x, 0 ≤ f v x
  hit : ∀ v i, q P (H v) i < 1

namespace Tests
variable {P} {ν : Type} [Fintype ν] (F : Tests P ν) (J : ℕ → ι)

def term (v : ν) (j : ℕ) := test P (F.H v) (F.w v) (F.f v) (past J j)
def total (j : ℕ) (x : ∀ i, Ω i) := ∑ v, F.term J v j x

omit [Fintype ν] in
theorem dep (v : ν) (j : ℕ) : Depends (past J j) (F.term J v j) :=
  test_depends _ _ _ _ _

omit [Fintype ν] in
theorem nonneg (v : ν) (j : ℕ) (x : ∀ i, Ω i) : 0 ≤ F.term J v j x :=
  test_nonneg _ _ _ _ _ _ (F.positive v) (F.observable v)

omit [Fintype ν] in
theorem mart (v : ν) (j : ℕ) (hj : J j ∉ past J j) (x : ∀ i, Ω i) :
    (reveal P (past J j) x).mean (F.term J v (j+1)) = F.term J v j x := by
  rw [restrict_mean P _ (J j) hj _ _ (by rw [← past_succ]; exact F.dep J v _)]
  simp only [term,past_succ]
  exact test_martingale _ _ _ _ _ _ _ hj

omit [Fintype ν] in
theorem variation (v : ν) (j : ℕ) (hj : J j ∉ past J j) (x : ∀ i, Ω i) :
    (reveal P (past J j) x).mean (fun y => |F.term J v (j+1) y - F.term J v j x|) ≤
      2 * ((if J j ∈ F.I v then 1 else 0) + q P (F.H v) (J j)) * F.term J v j x := by
  rw [restrict_mean P _ (J j) hj _ _ (by
    rw [← past_succ]; intro y z he; dsimp only; rw [F.dep J v (j+1) y z he])]
  simp only [term,past_succ]
  exact test_variation P (F.H v) (F.hit v) _ _ _ _ (F.support v)
    (F.observable v) (F.positive v) _ hj

variable {n : ℕ} {L U b : ℝ} (ok : ℕ → (∀ i, Ω i) → Prop)

/-- Instantiation with arbitrary stopping bounds determined by the past.
Only the joint jump bound has to be supplied for individual outcomes. -/
theorem reservations
    (hj : Set.InjOn J ↑(range n))
    (hok : ∀ j < n, ∀ x, ok (j+1) x → ok j x)
    (hpast : ∀ j < n, ∀ x y, Agree (past J j) x y → (ok j x ↔ ok j y))
    (hi : ∀ x, F.total J 0 x ≤ U)
    (hl : ∀ v, (F.I v).card + ∑ i ∈ past J n, q P (F.H v) i ≤ L)
    (hjmp : ∀ j < n, ∀ x, ok j x → ∀ a, (P (J j)).mass a ≠ 0 →
      ∑ v, |F.term J v (j+1) (Function.update x (J j) a) - F.term J v j x| ≤ b)
    {t : ℝ} (hL : 1 ≤ L) (hb : 0 < b) (ht : 0 < t) (hu : t ≤ U) :
    (independent P).prob (fun x => ∃ j < n, ok j x ∧ t ≤ |F.total J (j+1) x - F.total J 0 x|)
      ≤ 2 * Real.exp (-(t^2 / (96*L*U*b))) := by
  let T : Transport (∀ i, Ω i) ν n L U b 2 := {
    p := independent P
    K := fun j => reveal P (past J j)
    m := F.term J
    a := fun v j => (if J j ∈ F.I v then 1 else 0) + q P (F.H v) (J j)
    ok := ok
    mean := fun _ _ => total_mean P _
    hist := by
      intro j h x y hy
      have he := reveal_support P _ x y hy
      refine ⟨fun ho => (hpast j h x y he).mpr (hok j h y ho),?_⟩
      intro k hk
      have e : Agree (past J k) x y := fun i hi => he i (past_mono J hk hi)
      exact ⟨(hpast k (hk.trans_lt h) x y e).symm,fun v => (F.dep J v k _ _ e).symm⟩
    nonneg := F.nonneg J
    initial := hi
    cost := by
      intro i j
      exact add_nonneg (by split <;> norm_num) (q_nonneg _ _ _)
    budget := fun v => (weight_budget P J hj (F.I v) (F.H v)).trans (hl v)
    mart := fun j h x _ v => F.mart J v j (fresh J hj _ h) x
    variation := fun j h x _ v => F.variation J v j (fresh J hj _ h) x
    jump := by
      intro j h x ho y hy
      have he := reveal_support P _ x y hy
      have ha : Agree (past J (j+1)) y (Function.update x (J j) (y (J j))) := by
        rw [past_succ]
        intro i hi
        by_cases e : i = J j
        · subst i; simp
        rw [Function.update_of_ne e,he i ((mem_insert.mp hi).resolve_left e)]
      simp_rw [fun v => F.dep J v (j+1) y _ ha]
      apply hjmp j h x ho
      intro ht
      apply hy
      exact prod_eq_zero (mem_univ (J j)) (by simp only [freeze,ite_eq_right (fresh J hj j h),ht])
  }
  rw [show (96:ℝ) = 32*(2+1) by norm_num]
  exact T.concentration hL hb (by norm_num) ht hu

end Tests

end LinearCycles.Law
end
