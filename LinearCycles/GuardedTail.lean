module

public import LinearCycles.RowTail

/-! If the fixed arc reserves a site, the filtered row there vanishes. Otherwise the watch cutoff bounds its conditional mean, and each turn contributes at most thirty-six units divided by the degree. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}
variable (b : Arc V) {t : Turn V}
variable {θ : ℝ} {Y : Turn V → Draw X A → ℝ}
variable {H : Arc V → Choice X → Finset V}

theorem guarded_mean (ht : 0 < θ) (hd : 0 < d) (hn : ∀ z v, 0 ≤ F z v)
    (hw : ∀ u v, v ∉ H b u → influence P a Z W T F d b u v ≤ θ) (v : V) (u : Choice X) :
    (atArc P a b u).mean (fun x => ∑ q with b ∈ ends q, thin Z W T F d H q v x) ≤ θ := by
  by_cases he : v ∈ H b u
  · refine Eq.trans_le ((atArc P a b u).congr (g := fun _ => 0) ?_) ((Law.mean_const _ _).trans_le ht.le)
    intro x hx
    have hr : v ∈ H b (choices x b) := by rw [atArc_choice P a b u hx]; exact he
    refine sum_eq_zero fun q hq => ?_
    rcases (ends_pair q b).mp (mem_filter.mp hq).2 with rfl|rfl <;> simp [thin,hr]
  refine le_trans ?_ (hw u v he)
  rw [influence,div_eq_mul_inv,← Law.scale_right]
  refine Law.mono _ fun x => ?_
  unfold incident inc
  rw [Finset.sum_mul]
  refine sum_le_sum fun q _ => ?_
  exact (thin_range H hd.le hn q v x).2.trans_eq (div_eq_mul_inv _ _)

theorem guarded_tail (ht : 0 < θ) (hd : 0 < d) (hn : ∀ z v, 0 ≤ F z v)
    (hf : ∀ z v, F z v ≤ 36)
    (hw : ∀ u v, v ∉ H b u → influence P a Z W T F d b u v ≤ θ) (v : V) :
    (independent (sample P a)).prob (fun x =>
      10*θ ≤ ∑ q with b ∈ ends q, thin Z W T F d H q v x) ≤
      Real.exp (-(10*θ/(2*(2*(36/d))))) := by
  refine row_tail P a b (Y := fun q => thin Z W T F d H q v) ht (by positivity)
    (fun q x => (thin_range H hd.le hn q v x).1) ?_ (fun q => thin_dep _ _ _ _ _ _ q v)
    (guarded_mean P a b ht hd hn hw v)
  intro q x
  refine (thin_range H hd.le hn q v x).2.trans (div_le_div_of_nonneg_right ?_ hd.le)
  unfold load
  cases record Z W T q x with
  | none => exact (by norm_num : (0:ℝ) ≤ 36)
  | some z => exact hf z v

end LinearCycles.Sampling
end
