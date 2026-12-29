module

public import LinearCycles.TangentFar

/-! Insert the current density and normalization into the comparison calculation. Return the principal pair bounds at the corresponding round. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}

def fog (S : Scheme V) := exp (-(40*S.horizon))

def board (S : Scheme V) (N : ℕ) (p c M : ℝ) (k : ℕ) (Z : V × V → ℕ → ℝ) : Board V where
  signal := Z
  unit := c * phase N p k
  spent := M * elapsed N p (c*S.multiplier) k

def Controlled (S : Scheme V) (N : ℕ) (p c M : ℝ) :=
  Window N p (c*S.multiplier) S.fog ∧ 0 < c ∧ 0 < M ∧
    2 ≤ c*(N:ℝ)^2 ∧ 2*log N ≤ S.horizon ∧
    ∀ k, goal N/2 ≤ phase N p k → M * elapsed N p (c*S.multiplier) k ≤ 1/32

namespace Controlled
variable (hg : S.Controlled N p c M) (hk : goal N/2 ≤ phase N p k)
include hg hk

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem admissible (Z : V × V → ℕ → ℝ) : (S.board N p c M k Z).Admissible := by
  have hp := hg.1.clock.threshold.1
  have ht : 0 < phase N p k := by linarith only [hk,hp]
  exact ⟨mul_pos hg.2.1 ht,mul_nonneg hg.2.2.1.le (hg.1.elapsed_nn k),hg.2.2.2.2.2 k hk⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem floor (Z : V × V → ℕ → ℝ) : 1 ≤ (S.board N p c M k Z).unit * (N:ℝ)^12 := by
  have hp := hg.1.clock.pos
  have hh := hg.2.2.2.1
  have he : 1 ≤ phase N p k * (N:ℝ)^10 * 2 := by
    rw [goal, rpow_neg hp.le,show (10:ℝ) = ↑(10:ℕ) by norm_num,rpow_natCast] at hk
    have hd := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (N:ℝ)^10)
    rw [div_mul_eq_mul_div,inv_mul_cancel₀ (by positivity)] at hd
    linarith only [hd]
  have hu := mul_le_mul hh he zero_le_one (by linarith only [hh])
  change 1 ≤ c * phase N p k * (N:ℝ)^12
  linarith only [hu]

omit [DecidableEq I] in
theorem principal
    (hc : S.Affordable D (S.board N p c M k Z) s.item N)
    (hf : S.FarBound D s)
    (hl : ∀ i ∈ s.waiting, 8/10 ≤ rawAmount s i)
    (hu : ∀ i ∈ s.waiting, rawAmount s i ≤ 12/10)
    (he : D.Capped s T)
    (hb : ∀ i ∈ s.waiting, ∀ v ∉ D.ends i, D.site s i v ≤ smallLoad N) :
    D.Principal T S.metric N p (c*S.multiplier) S.fog k s := by
  refine ⟨hl,hu,he,hb,fun v z => ?_⟩
  refine (pair_control hc (hg.admissible hk Z) hf v z).trans_eq ?_
  unfold board fog
  dsimp only
  ring

end Controlled
end Scheme

end LinearCycles.ListChoice
end
