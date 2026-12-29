module

public import LinearCycles.ArcInfluence
public import LinearCycles.GuardSet

/-! A sampled arc reserves the sites where its conditional expected load is above threshold. Control both the number reserved and the total hit probability at a fixed site. -/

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
variable (θ : ℝ) {ρ δ : ℝ} {N : ℕ}

def watch (b : Arc V) (u : Choice X) : Finset V :=
  univ.filter fun v => θ < influence P a Z W T F d b u v

theorem mem_watch (b : Arc V) (u : Choice X) (v : V) :
    v ∈ watch P a Z W T F d θ b u ↔ θ < influence P a Z W T F d b u v := by simp [watch]

theorem watch_rare (ht : 0 ≤ θ) (b : Arc V) :
    (arcLaw X a b).prob (fun u => (watch P a Z W T F d θ b u).Nonempty) ≤
      2*p*∑ v, J b v := by
  have ha := active_mean X a b (fun _ _ => 1)
  simp only [Law.mean_const,mul_one] at ha
  refine le_trans (Law.mono _ ?_) ha.le
  rintro (_|⟨c,y,g⟩)
  · have he : watch P a Z W T F d θ b none = ∅ := by
      ext v
      simp [mem_watch,influence_zero,not_lt.mpr ht]
    simp [he,color]
  simp only [ite_eq_left (show ∃ j, color X j b (some (c,y,g)) from ⟨c,y,g,rfl⟩)]
  split <;> norm_num

variable {Z T F θ}
variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
include h
theorem watch_card (hd : 1 ≤ p*m) (hL : 0 ≤ L)
    (hn : ∀ z v, 0 ≤ F z v) (hf : ∀ z, ∑ v, F z v ≤ L) (b : Arc V) (u : Choice X) :
    ((watch P a₀ Z W T F (p*m) θ b u).card:ℝ)*θ ≤ 20*L := by
  refine le_trans ?_ (influence_total P W h a₀ hd hL hn hf b u)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun v hv => ((mem_watch _ _ _ _ _ _ _ _ _ _ _).mp hv).le) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
    influence_nn _ _ _ _ _ _ _ hn (zero_le_one.trans hd) _ _ _

theorem watch_site (he : ∀ u j v, P.rejected u j v → T u j v = 0)
    (hn : ∀ z v, 0 ≤ F z v) (v : V) :
    θ * (∑ b, (arcLaw X a₀ b).prob (fun u =>
      v ∈ watch P a₀ Z (arcWeight T Z o) T F (p*m) θ b u)) ≤ 128*p*P.bill (fun z => F z v) := by
  refine le_trans ?_ (influence_site P h a₀ he hn v)
  rw [Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [Law.prob,← Law.scale]
  apply Law.mono
  intro u
  split
  next hr => exact (mul_one θ).le.trans ((mem_watch _ _ _ _ _ _ _ _ _ _ _).mp hr).le
  rw [mul_zero]
  exact influence_nn _ _ _ _ _ _ _ hn (mul_nonneg a₀.rate.le h.hb.le) _ _ _

end LinearCycles.Sampling
end
