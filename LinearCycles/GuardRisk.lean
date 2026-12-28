module

public import LinearCycles.GuardPowers

/-! The probability of a single locally stopped failure is exponentially small. The only jump allowance left to supply is for terms involving the disclosed coordinate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {A B : Finset (I × V)} {a c : I} {v : V} {m : I × V} {z : ν}
variable {J : ℕ → ι} {x : ∀ i, Ω i}
variable {c₀ : ℝ} {Q : Slots I V} {E : Experiment P V ρ δ N}
variable {S : Finset ι} {r : Finset ν} {w : ℝ}
open Sites Pieces Filter
variable {F₀ D₂ J₀ B k l : ℕ} {η : ℝ}
namespace Collection
variable [Fintype ν] (F : Collection E I ν D K c₀ (markFactor N F₀))

omit [Fintype ν] [DecidableEq ι] in
theorem budget_large (hn : 200 ≤ N) (hr : ρ ≤ 1) (hd : F.domain.card ≤ N^2)
    (hi : ∀ z, (F.coords z).card ≤ 6) (z : ν) :
    ((F.coords z).card:ℝ) + F.domain.card * ρ ≤ (N:ℝ)^110 := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ : ((F.coords z).card:ℝ) ≤ 6 := by exact_mod_cast hi z
  have h₂ : (F.domain.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hd
  have h₃ := (mul_le_of_le_one_right (Nat.cast_nonneg _) hr).trans h₂
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ (N:ℝ)) (by decide : (3:ℕ) ≤ 110))
  nlinarith only [h₁,h₃,hu,mul_le_mul_of_nonneg_right hu (sq_nonneg (N:ℝ)),
    show 1 ≤ (N:ℝ)^2 from one_le_pow₀ (by linarith)]

theorem risk (hj : Set.InjOn J ↑(range n))
    (hn : 200 ≤ N) (hr : ρ ≤ 1) (hd : F.domain.card ≤ N^2)
    (hi : ∀ z, (F.coords z).card ≤ 6)
    (h₀ : ∀ x, (F.tests A).total J 0 x ≤ (N:ℝ)^110)
    (hk : 2*k+241 ≤ l) (hl : l ≤ F₀) (hb : b ≤ cutoff N l/2) :
    (independent P).prob (F.failure A J n ((N:ℝ)^110) b (cutoff N k)) ≤ exp (-((N:ℝ)^20)) := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have hs : 1 ≤ (N:ℝ) := by linarith
  have hx : cutoff N F₀ ≤ cutoff N l := inv_anti₀ (by positivity) (pow_le_pow_right₀ hs hl)
  have hm : 3 * F.hitPrice ((N:ℝ)^110) ≤ cutoff N F₀/2 := mark_saving hn (by omega) hd
  refine (F.transport hj h₀ (F.budget_large hn hr hd hi) (η := cutoff N l)
    (by linarith) (one_le_pow₀ hs) (by unfold cutoff; positivity) (by unfold cutoff; positivity)
    ?_).trans (disclosure_tail hn hk)
  exact (inv_le_one_of_one_le₀ (one_le_pow₀ hs)).trans (one_le_pow₀ hs)

end Collection

end LinearCycles.Guards
end
