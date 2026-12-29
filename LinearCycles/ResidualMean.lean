module

public import LinearCycles.ResidualPayment

/-! At a single site deletion can only decrease the expected load. Summed over all sites at an arc it costs at most twenty times the total turn bound times the probability of sampling the arc. -/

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
variable (Z : Finset V) (W : Kernel V) (T : Triple V) (F : A → V → ℝ) (d : ℝ)
  (H : Arc V → Choice X → Finset V)

def activity (p : ℝ) (J : Arc V → V → ℝ) (b : Arc V) := 2*p*∑ v, J b v

theorem activity_mean (X : Digraph V) (b : Arc V) :
    (arcLaw X a b).mean (fun u => if ∃ j, color X j b u then 1 else 0) = activity p J b := by
  simpa only [Law.mean_const,mul_one,activity] using active_mean X a b (fun _ _ => 1)

variable {Z W T F d}

theorem thin_site (hd : 0 < d) (hn : ∀ z v, 0 ≤ F z v) (v : V) :
    ∑ q, (independent (sample P a)).mean (thin Z W T F d H q v) ≤
      (∑ q, cost P a Z W T q (fun z => F z v))/d := by
  rw [Finset.sum_div]
  refine sum_le_sum fun q _ => ?_
  refine (Law.mono _ (fun x => (thin_range H hd.le hn q v x).2)).trans_eq ?_
  rw [show (fun x : Draw X A => load Z W T (fun z => F z v) x q/d) =
    (fun x => load Z W T (fun z => F z v) x q*d⁻¹) by simp only [div_eq_mul_inv],
    Law.scale_right,div_eq_mul_inv]
  rfl

theorem thin_influence (hd : 0 < d) (hn : ∀ z v, 0 ≤ F z v) (v : V) (b : Arc V) :
    through ends (fun q => (independent (sample P a)).mean (thin Z W T F d H q v)) b ≤
      (arcLaw X a b).mean (fun u => influence P a Z W T F d b u v) := by
  simp only [through,influence,div_eq_mul_inv,Law.scale_right,atArc_mean]
  unfold incident inc
  rw [Law.sum,Finset.sum_mul]
  simp only [Finset.sum_filter]
  refine sum_le_sum fun q _ => ?_
  by_cases hq : b ∈ ends q
  · simp only [ite_eq_left hq]
    rw [← Law.scale_right]
    exact Law.mono _ fun x => (thin_range H hd.le hn q v x).2.trans_eq (div_eq_mul_inv _ _)
  simp [hq]

variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
include h

theorem thin_total (W : Kernel V) (hd : 1 ≤ p*m) (hL : 0 ≤ L)
    (hn : ∀ z v, 0 ≤ F z v) (hf : ∀ z, ∑ v, F z v ≤ L) (b : Arc V) :
    ∑ v, through ends (fun q =>
      (independent (sample P a₀)).mean (thin Z W T F (p*m) H q v)) b ≤
        activity p (joint T Z o) b * (20*L) := by
  refine (sum_le_sum fun v _ => thin_influence P a₀ H (zero_lt_one.trans_le hd) hn v b).trans ?_
  rw [← Law.sum,← activity_mean a₀ X,← Law.scale_right]
  apply Law.mono
  rintro (_|⟨j,u,g⟩)
  · simp [influence_zero,color]
  rw [ite_eq_left (show ∃ i, color X i b (some (j,u,g)) from ⟨j,u,g,rfl⟩),one_mul]
  exact influence_total P W h a₀ hd hL hn hf b _

end LinearCycles.Sampling
end
