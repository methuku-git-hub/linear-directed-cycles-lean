module

public import LinearCycles.StrongPowers
public import LinearCycles.GuardActual

/-! At a strong root the overlap multiplier has a small initial mean even after a restriction. The argument uses its second moment and counts visits to the root only once. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}
variable {d J₀ : ℕ} {v : V} {g f : T → ℝ}

theorem strong_mean (hn : 1 ≤ (N:ℝ)) (hv : F.strong N d v)
    (hg : F.law.mean (fun o => (g o)^2) ≤ 12) :
    F.law.mean (fun o => throughSite F.slots (F.visit o) v * g o) ≤ 13*cutoff N (d/2) := by
  have hp : 0 < (N:ℝ) := by linarith
  let q := cutoff N (d/2)
  have hq : 0 < q := by unfold q cutoff; positivity
  have h₂ : F.site v ≤ q^2 := by
    refine le_trans (le_of_lt (show F.site v < _ from hv)) ?_
    rw [show q = ((N:ℝ)^(d/2))⁻¹ from rfl, inv_pow,← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (by omega))
  have he (o : T) : q * (throughSite F.slots (F.visit o) v * g o) ≤
      q^2 * (g o)^2 + throughSite F.slots (F.visit o) v := by
    rw [← mul_pow]
    unfold throughSite
    split
    · nlinarith only [sq_nonneg (q*g o-1/2)]
    simp [sq_nonneg]
  apply le_of_mul_le_mul_left _ hq
  have hh := F.law.mono he
  rw [Law.scale,Law.plus,Law.scale] at hh
  refine hh.trans ?_
  change q^2 * F.law.mean (fun o => (g o)^2) + F.site v ≤ q*(13*q)
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg q),h₂]

variable [Fintype V]

def rootedPrices (F : Sites.Family T (Place p) V) (Y : T → Finset (Place p))
    (N D₂ : ℕ) (hf : ∀ o, 0 ≤ f o) :=
  beginPrices F Y N (w := fun o => F.start N D₂ o * f o)
    (fun o => mul_nonneg (F.start_le _ _ o).1 (hf o))

theorem root_zero (hn : 1 ≤ (N:ℝ)) (hv : F.strong N d v)
    (hg : F.law.mean (fun o => (g o)^2) ≤ 12) (hf : ∀ o, 0 ≤ f o)
    (hh : ∀ o, f o ≤ throughSite F.slots (F.visit o) v * g o)
    (Y : T → Finset (Place p)) (F₀ D₂ : ℕ) :
    scaled F₀ (rootedPrices F Y N D₂ hf) ∅ ≤ 13*cutoff N (d/2) := by
  simp only [scaled,card_empty,pow_zero,one_mul,rootedPrices,begin_empty]
  refine le_trans ?_ (strong_mean hn hv hg)
  exact sum_le_sum fun o _ => mul_le_mul (F.start_le _ _ _).2 (hh o) (hf o) (F.law.nonneg _)

end LinearCycles.Guards
end
