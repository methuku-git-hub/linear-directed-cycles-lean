module

public import LinearCycles.UpdateComparison
public import LinearCycles.Variance

/-! Separate the expected normalization error into omitted hits, the average energy loss and the mixed moment of each omitted correction. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Retained
variable {D : Lists I V Ω} {q : Item Ω} {x : Proposals Ω}
    {R U : Retained V} {r : Key V → ℝ} {c : ℝ}
    {P : Law (Proposals Ω)} {F : Proposals Ω → Key V → ℝ}
variable {t d : Proposals Ω → ℝ} {β : Key V}

def Dominated (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (F : Proposals Ω → Key V → ℝ)
    (t : Proposals Ω → ℝ) :=
  ∀ x, (∑ j ∈ R.keys, |F x j|) ≤ t x ∧ (R.hit D q x → 1 ≤ t x)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem Dominated.subset (ht : R.Dominated D q F t) (hs : U.sites ⊆ R.sites)
    (hk : U.keys ⊆ R.keys) : U.Dominated D q F t := by
  intro x
  exact ⟨(sum_le_sum_of_subset_of_nonneg hk fun _ _ _ => abs_nonneg _).trans (ht x).1,
    fun hj => (ht x).2 (hit_mono hs hj)⟩

theorem Dominated.mean (ht : R.Dominated D q F t) (P : Law (Proposals Ω)) :
    |R.normalizer D q P F - 1| ≤ 2 * P.mean t := by
  have hb (x : Proposals Ω) : |R.numerator D q (F x) x - 1| ≤ 2*t x :=
    Capped.raw_near (ht x).1 (ht x).2
  have hl := P.mono (fun x => (neg_le_abs _).trans (hb x))
  have hu := P.mono (fun x => (le_abs_self _).trans (hb x))
  simp only [neg_sub,Law.minus,Law.mean_const,Law.scale] at hl hu
  unfold normalizer
  exact abs_le.mpr ⟨by linarith only [hl],hu⟩

theorem Dominated.floor (ht : R.Dominated D q F t) (hp : P.mean t ≤ 1/6) :
    2/3 ≤ R.normalizer D q P F := by
  linarith only [(abs_le.mp (ht.mean P)).1,hp]

def penalty (P : Law (Proposals Ω)) (F : Proposals Ω → Key V → ℝ)
    (t : Proposals Ω → ℝ) (j : Key V) :=
  5 * P.mean (fun x => t x * |F x j|) - P.mean (fun x => F x j)

theorem Dominated.cost (ht : R.Dominated D q F t)
    (hs : U.sites ⊆ R.sites) (hk : U.keys ⊆ R.keys)
    (hd : ∀ x, 0 ≤ d x) (he : ∀ x, R.hit D q x → ¬ U.hit D q x → 1 ≤ d x)
    (P : Law (Proposals Ω)) :
    U.normalizer D q P F - R.normalizer D q P F ≤
      2 * P.mean d + ∑ j ∈ R.keys \ U.keys, penalty P F t j := by
  have hh := P.mono fun x =>
    Capped.raw_error hk (hit_mono hs) (hd x) (he x) (ht x).1 (ht x).2
  simp only [Finset.mul_sum,mul_assoc,Law.plus,Law.minus,Law.scale,Law.sum] at hh
  simp only [penalty,sum_sub_distrib,normalizer,numerator]
  linarith only [hh]

theorem energy_cost {Z : V × V → ℕ → ℝ} {Y : Proposals Ω → V × V → ℕ → ℝ}
    {G : Proposals Ω → ℝ} (hb : 0 < β.2)
    (hF : ∀ x, F x β = Scheme.shift Z (Y x) β)
    (he : ∀ x, Y x β.1 β.2 = Z β.1 β.2 + P.center G x) (t : Proposals Ω → ℝ) :
    penalty P F t β ≤ 5 * P.mean (fun x => t x * |F x β|) +
      (β.2:ℝ)^2 * P.mean (fun x => (G x)^2) := by
  have hn : 0 < (β.2:ℝ) := by exact_mod_cast hb
  have hh := Feedback.expected_adjust (by positivity : 0 < (β.2:ℝ)^2) (Z β.1 β.2) P (P.center G)
  have hu : P.mean (fun x => F x β) =
      P.mean (fun x => Feedback.adjust ((β.2:ℝ)^2) (Z β.1 β.2) (P.center G x)) := by
    refine P.congr fun x _ => ?_
    rw [hF,Scheme.shift,Scheme.contribution,Scheme.contribution,he]
    rfl
  rw [P.center_mean,P.center_square,← hu] at hh
  unfold penalty
  linarith only [hh,mul_nonneg (sq_nonneg (β.2:ℝ)) (sq_nonneg (P.mean G))]

end Retained

end LinearCycles.ListChoice
end
