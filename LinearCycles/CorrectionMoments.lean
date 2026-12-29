module

public import LinearCycles.OmissionSum

/-! With centered updates on the actual law, the two moment bounds for a correction imply an inverse fourth power bound on its normalization cost. -/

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
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}

def nextSignal (P : Law (Proposals Ω)) (Z : V × V → ℕ → ℝ)
    (G : Key V → Proposals Ω → ℝ) (x : Proposals Ω) (a : V × V) (h : ℕ) :=
  Z a h + P.center (G ⟨a,h⟩) x

def correction (P : Law (Proposals Ω)) (Z : V × V → ℕ → ℝ)
    (G : Key V → Proposals Ω → ℝ) (x : Proposals Ω) :=
  shift Z (nextSignal P Z G x)

def correctionFactor (C : ℝ) := 5*C+1

structure Moments (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (P : Law (Proposals Ω))
    (Z : V × V → ℕ → ℝ) (G : Key V → Proposals Ω → ℝ) (m : Proposals Ω → ℝ)
    (C θ : ℝ) : Prop where
  dom : (S.full D q).Dominated D q (correction P Z G) m
  small : P.mean m ≤ 1/6
  mixed : ∀ j ∈ (S.full D q).keys,
    P.mean (fun x => m x * |correction P Z G x j|) ≤ C * θ * psi j.2 ^ 4
  square : ∀ j ∈ (S.full D q).keys,
    P.mean (fun x => (G j x)^2) ≤ θ * psi j.2 ^ 15

theorem psi_range {u : ℝ} : 0 < psi u ∧ psi u ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩

theorem psi_small {u : ℝ} (hu : 2 ≤ u) : u * psi u ≤ 1 := by
  have hp : 0 < 1+u := by linarith only [hu]
  have hl : 1 ≤ log (1+u) :=
    (le_log_iff_exp_le hp).mpr (exp_one_lt_three.le.trans (by linarith only [hu]))
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith only [hu] : u ≤ 1+u)
    psi_range.1.le) ?_
  nth_rw 1 [← exp_log hp]
  rw [psi,← exp_add,exp_le_one_iff]
  nlinarith only [hl]

theorem moment_power {u : ℝ} (hu : 2 ≤ u) (hc : 0 ≤ C) (ht : 0 ≤ θ) :
    5*(C*θ*psi u^4) + u^2*(θ*psi u^15) ≤ correctionFactor C * θ / u^4 := by
  have hp : 0 < u := by linarith only [hu]
  have hh : 0 ≤ u * psi u := mul_nonneg hp.le psi_range.1.le
  have ha := pow_le_one₀ hh (psi_small hu) (n := 4)
  have hb : (u * psi u)^6 * psi u^9 ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg hh _) (pow_le_one₀ psi_range.1.le psi_range.2)).trans
      (pow_le_one₀ hh (psi_small hu))
  rw [le_div_iff₀ (by positivity)]
  unfold correctionFactor
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hc ht),mul_le_mul_of_nonneg_left hb ht]

theorem Moments.penalty (hm : S.Moments D q P Z G m C θ) (hc : 0 ≤ C) (ht : 0 ≤ θ)
    (hj : j₀ ∈ (S.full D q).keys) :
    Retained.penalty P (correction P Z G) m j₀ ≤ correctionFactor C * θ / (j₀.2:ℝ)^4 := by
  have hi := level_pos (mem_filter.mp (key_full.mp hj).2).1
  have hp : 0 < j₀.2 := by omega
  refine (Retained.energy_cost (G := G j₀) (Z := Z) (Y := nextSignal P Z G) hp
    (fun _ => rfl) (fun _ => rfl) m).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (hm.mixed _ hj) (by norm_num))
    (mul_le_mul_of_nonneg_left (hm.square _ hj) (sq_nonneg _))).trans
      (moment_power (by exact_mod_cast hi) hc ht)

end Scheme

end LinearCycles.ListChoice
end
