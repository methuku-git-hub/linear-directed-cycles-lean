module

public import LinearCycles.RoundActivation

/-! The expected loss on activation and the resulting upper bound on the mass retained after masking each family's own proposal. -/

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
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
open Filter
variable [Fintype V]
variable {g₂ : V → ℝ} {x₀ y₀ : V}
variable {q' : Item Ω}


def maskLimit (N : ℕ) (p : ℝ) := 1 - p + p * hitRate N + 3 * (p * trialRate N 2000)

omit [Fintype V] in
theorem mask_eq (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (a : V × V) (q : Item Ω) (x : Proposals Ω) :
    S.maskedAt D B W P T N a q x =
      S.tangent D B W a q * (S.factorAt D B W P T N q (S.keep D a q) x -
        S.factorAt D B W P T N q (S.keep D a q) x * onBit (x q.1)) := by
  by_cases he : x q.1 = none <;>
    simp [maskedAt,inactive,multiplierAt,factorAt,Retained.factor,onBit,he]

variable {ha : D.Trial s p}
namespace Round
variable (hr : S.Round D B T A N p θ s ha)
include hr

theorem activation_loss (hR : S.Subrule D q R) (hq : q.1 ∈ s.waiting) :
    p - p * hitRate N ≤ (independent ha.law).mean (fun x =>
      S.factorAt D B s.item (independent ha.law) T N q R x * onBit (x q.1)) := by
  have hh (x : Proposals Ω) : onBit (x q.1) -
      S.factorAt D B s.item (independent ha.law) T N q R x * onBit (x q.1) ≤
      9 * (D.tally (independent ha.law) (S.listVector D B s.item q) x * onBit (x q.1)) := by
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (hr.toSmooth.deviation hR x)).1
      (bit_range (x q.1)).1]
  have he := (independent ha.law).mono hh
  rw [Law.minus,ha.bit_probability,ite_eq_left hq,Law.scale] at he
  linarith only [he,hr.activation_tally q.1 q]

theorem mask_mean (a : V × V) (q : Item Ω) :
    (independent ha.law).mean (S.maskedAt D B s.item (independent ha.law) T N a q) ≤
      S.tangent D B s.item a q * maskLimit N p := by
  rw [funext (S.mask_eq D B s.item (independent ha.law) T N a q),Law.scale,Law.minus]
  by_cases hq : q.1 ∈ s.waiting
  · refine mul_le_mul_of_nonneg_left ?_ (tangent_nn hr.board hr.weight _ _ _ _)
    unfold maskLimit
    linarith only [(hr.toSmooth.expectation (S.sub_keep D a q)).2,
      hr.activation_loss (S.sub_keep D a q) hq]
  have hh : S.tangent D B s.item a q = 0 := by
    simp [tangent,compare,State.item,s.gone q.1 hq]
  rw [hh,zero_mul,zero_mul]

theorem mask_sum (a : V × V) :
    (independent ha.law).mean (S.maskedSum D B s.item (independent ha.law) T N a) ≤
      S.share D B s.item a * maskLimit N p := by
  rw [← S.tangent_total,mass,Finset.sum_mul]
  unfold maskedSum
  rw [Law.sum]
  exact sum_le_sum fun q _ => hr.mask_mean a q

end Round
end Scheme

end LinearCycles.ListChoice
end
