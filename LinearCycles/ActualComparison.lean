module

public import LinearCycles.SavedBudget
public import LinearCycles.RecursiveComparison

/-! Specialize the two row comparisons to the recursive signal update at the next phase. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset (I × I)} {C : Finset I} {f : ∀ i, Ω i} {s' : State I V Ω}
  {B' : Board V} {M c₀ : ℝ} {Z : V × V → ℕ → ℝ}

def nextBoard (F : RoundData I V Ω) (k : ℕ) (c₀ M : ℝ) (x : Proposals Ω) :=
  F.S.board F.N F.p c₀ M (k+1) (F.S.newSignal F.D F.B F.s.item F.P x)

structure Current (F : RoundData I V Ω) (k : ℕ) (c₀ M : ℝ) (Z : V × V → ℕ → ℝ) : Prop where
  controlled : F.S.Controlled F.N F.p c₀ M
  normalize : F.S.normalizationFactor F.A (mixedFactor F.A) ≤ M
  board : F.B = F.S.board F.N F.p c₀ M k Z
  time : F.θ = theta F.N F.p (c₀*F.S.multiplier) k
  active : goal F.N < phase F.N F.p k
  principal : F.D.Principal F.T F.S.metric F.N F.p (c₀*F.S.multiplier) F.S.fog k F.s

namespace Current
variable (ht : F.Current k c₀ M Z)
include ht

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem before : goal F.N / 2 ≤ phase F.N F.p k := by
  linarith only [ht.active,ht.controlled.1.clock.threshold.1]

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem later : goal F.N / 2 ≤ phase F.N F.p (k+1) := by
  have he := mul_le_mul ht.active.le ht.controlled.1.clock.decay.1 (by norm_num)
    (ht.controlled.1.phase_range k).1
  rw [phase,pow_succ]
  exact le_trans (by rw [div_eq_mul_one_div]) he

omit [Fintype V] in
theorem admissible (x : Proposals Ω) : (F.nextBoard k c₀ M x).Admissible :=
  ht.controlled.admissible ht.later _

variable (hr : F.Ready)
include hr

theorem compared_weight (hw : ∀ q, s'.item q ≤ F.preliminary x q)
    (ha : a ∈ F.S.tests F.D q) :
    F.S.compare F.D (F.nextBoard k c₀ M x) s'.item a q ≤
      F.S.compare F.D F.B F.s.item a q * F.change true q (F.S.keep F.D a q) x := by
  let U := F.S.corrections F.D F.B F.s.item F.P
  let B' := F.nextBoard k c₀ M x
  have hd : B'.spent - F.B.spent = M*F.θ := by
    unfold B' nextBoard
    rw [ht.board,ht.time]
    simp only [Scheme.board,elapsed_step,mul_add,add_sub_cancel_left]
  have hn : F.B.spent ≤ B'.spent :=
    sub_nonneg.mp (hd.symm ▸ mul_nonneg ht.controlled.2.2.1.le hr.round.intensity)
  have he := hr.round.toInteractive.normalized (mem_tests.mp ha).1 ht.normalize q
  rw [← hd] at he
  have hu : U x = Scheme.shift F.B.signal B'.signal := rfl
  refine le_trans ?_ (update_compare (W := F.s.item) (hr.round.weight q) hu hn he F.T F.N)
  exact mul_le_mul_of_nonneg_right (hw q) (F.S.factor_pos _ _ _ _).le

theorem actual (hrem : F.D.Removed F.s s' (served x H) f)
    (hw : ∀ q, s'.item q ≤ F.preliminary x q) (hp : F.S.paid F.D F.B F.s.item F.N F.p H) :
    F.Compared x (F.nextBoard k c₀ M x) s' := by
  refine ⟨hw,fun q a ha => ht.compared_weight hr hw ha,fun a _ => ?_⟩
  have hj := hr.round.toInteractive
  rw [ht.board,ht.time] at hj
  rw [ht.board] at hp
  have hw' (q) : s'.item q ≤ F.S.updated F.D F.P F.T F.N
      (F.S.corrections F.D F.B F.s.item F.P) x F.s.item q := hw q
  rw [ht.board] at hw'
  have he := ht.controlled.recursive_comparison (a := a) hr.round.pins ht.principal F.trial
    ht.normalize ht.before ht.later hj hrem hw' hp
  unfold nextBoard X
  rw [ht.board]
  exact sub_le_iff_le_add'.mp he

end Current
end RoundData

end LinearCycles.ListChoice
end
