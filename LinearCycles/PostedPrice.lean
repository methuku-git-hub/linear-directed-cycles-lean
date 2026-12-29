module

public import LinearCycles.AcceptedFee

/-! Compare an actual surviving row with the preliminary direct price. Handle the potentially signed signal correction only after bounding the new nonnegative price. -/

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

def nextY (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (x : Proposals Ω) := Signals (signalSlope F.N F.d) (F.nextWeak cuts x)

structure Compared (F : RoundData I V Ω) (x : Proposals Ω) (B' : Board V)
    (s' : State I V Ω) : Prop where
  le : ∀ q, s'.item q ≤ F.preliminary x q
  weight : ∀ q a, a ∈ F.S.tests F.D q →
    F.S.compare F.D B' s'.item a q ≤
      F.S.compare F.D F.B F.s.item a q * F.change true q (F.S.keep F.D a q) x
  score : ∀ a, F.S.valid a → F.S.score F.D B' s'.item a ≤ F.S.score F.D F.B F.s.item a + F.X a x

namespace Compared
variable (hc : F.Compared x B' s')
include hc

omit [Fintype V] in
theorem clipped (q : Item Ω) :
    min 1 (F.S.excess F.D B' s'.item q) ≤ F.clipped q x := by
  refine min_le_min le_rfl (sum_le_sum fun a ha => ?_)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (hc.score a (mem_tests.mp ha).1) le_rfl) 2

omit [Fintype V] in
theorem compare_sum (q : Item Ω) :
    s'.item q * ((∑ a ∈ F.S.tests F.D q, F.S.factor F.D B' a q)/(F.N:ℝ)^30) ≤
      F.s.item q * ((∑ a ∈ F.S.tests F.D q, F.S.factor F.D F.B a q *
        F.change true q (F.S.keep F.D a q) x)/(F.N:ℝ)^30) := by
  rw [← mul_div_assoc,← mul_div_assoc,Finset.mul_sum,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a ha => ?_) (by positivity)
  rw [← mul_assoc]
  exact hc.weight q a ha

theorem row_price (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (q : Item Ω) :
    s'.item q * F.L.prices F.S F.D B' (F.nextY cuts x) s'.item q ≤
      F.s.item q * (F.direct true q x + F.row true q x * F.extra cuts q x) := by
  let z := signalPrice F.D (F.nextY cuts x) q
  have hn : 0 ≤ z := signal_nn (fun _ => (exp_pos _).le) _ _
  have hu := mul_le_mul (hc.le q) (add_le_add (hc.clipped q) (le_refl z))
    (add_nonneg (le_min zero_le_one (sum_nonneg fun _ _ => sq_nonneg _)) hn)
    ((show 0 ≤ s'.item q from s'.nonneg _ _).trans (hc.le q))
  rw [prices,Scheme.price,add_assoc,mul_add]
  refine (add_le_add (hc.compare_sum q) hu).trans_eq ?_
  have he : z = signalPrice F.D F.Y q + F.extra cuts q x := F.next_price cuts q x
  rw [he,direct,RoundData.preliminary]
  ring

end Compared
end RoundData

end LinearCycles.ListChoice
end
