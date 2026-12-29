module

public import LinearCycles.RemoteTests

/-! An explicit version of the local lemma retaining the avoidance ratio for every subcollection. The extra slack makes the loss for five extra coordinates at most two. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}
namespace Family
variable (F : Family V Ω)


def share (L : ℝ) (i : F.Id) := bill F.size L i / 16
variable (h : F.Bounds P X r o L H) (hl : 0 ≤ L) (hh : L+21 ≤ H)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
include hl in
theorem share_bounds (i : F.Id) : 0 ≤ F.share L i ∧ F.share L i ≤ 1/2 := by
  have hh : bill F.size L i ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  unfold share
  exact ⟨div_nonneg (exp_pos _).le (by norm_num),by linarith⟩

include h hl in
theorem remote_cost (J : Finset F.Id)
    (hp : ∀ K ⊂ J, ∀ i ∈ J, i ∉ K →
      (1 - F.share L i) * F.success P K ≤ F.success P (insert i K)) (W : Finset V) :
    F.success P (F.remote X r W J) ≤ exp (W.card/32) * F.success P J := by
  have ha := F.chain P J (F.share L) (fun i => (F.share_bounds hl i).1)
    (fun i => (F.share_bounds hl i).2) hp (sdiff_subset : F.remote X r W J ⊆ J)
  refine ha.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) ((independent P).prob_range _).1)
  unfold share
  rw [← sum_div]
  have ht := F.remote_bill P h W J
  unfold remote at ht
  linarith only [ht]

include h hl hh

theorem retention (J : Finset F.Id) (i : F.Id) :
    (1-F.share L i) * F.success P J ≤ F.success P (insert i J) := by
  revert i
  refine Finset.strongInductionOn J ?_
  intro J ih i
  ·
    have hc := F.remote_cost P h hl J (fun K hk j _ _ => ih K hk j) (F.centers i)
    have hu := F.remote_mean P h (W := F.centers i) (f := flag (F.bad i))
      (by intro x; unfold flag; split <;> norm_num)
      (fun x y hx hy he => by simp only [flag,h.reads i x y hx hy he]) J
    have hd : (independent P).mean (flag (F.bad i)) ≤ exp (-H*F.size i) := h.rare i
    have hp := hu.trans (mul_le_mul hd hc ((independent P).prob_range _).1 (exp_pos _).le)
    have hm : exp (-H*F.size i) * exp ((F.centers i).card/32) ≤ F.share L i := by
      have hn : (1:ℝ) ≤ F.size i := by exact_mod_cast h.positive i
      have hw : ((F.centers i).card:ℝ) ≤ F.size i := by exact_mod_cast h.length i
      rw [share,le_div_iff₀ (by norm_num)]
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 16] : (16:ℝ) ≤ exp 16)
        (by positivity)) ?_
      rw [← exp_add,← exp_add,bill,exp_le_exp]
      linarith only [hw,hn,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (F.size i))]
    rw [← F.avoid_difference,← mul_assoc] at hp
    have hn := hp.trans (mul_le_mul_of_nonneg_right hm
      (show 0 ≤ F.success P J from ((independent P).prob_range _).1))
    linarith only [hn]

theorem success_positive (J : Finset F.Id) : 0 < F.success P J := by
  induction J using Finset.induction_on with
  | empty => simp [success,prob,safe]
  | @insert i J _ ih =>
    exact (mul_pos (by linarith [(F.share_bounds hl i).2] : 0 < 1-F.share L i) ih).trans_le
      (F.retention P h hl hh J i)

end Family

end LinearCycles.Law
end
