module

public import LinearCycles.FactorArithmetic

/-! Multiplier means, pointwise error and the mean square of the remainder after centering the numerator, for either comparison rule. -/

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


structure Smooth (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (Λ : ∀ i, Law (Option (Ω i))) (T : I → V → ℝ) (A : ℝ) (N : ℕ) (p θ : ℝ) : Prop
    extends S.Interactive D B W Λ A N p θ where
  pins : D.Pins T N
  charge : ChargeScale N
  rare : ∀ i, (independent Λ).mean (D.mixing T N i) ≤ p * trialRate N 2000

theorem Interactive.smooth (ha : D.Trial s p) (hi : S.Interactive D B W ha.law A N p θ)
    (ht : D.Pins T N) (hn : ChargeScale N) : S.Smooth D B W ha.law T A N p θ :=
  ⟨hi,ht,hn,ha.rare ht hi.short hn (fun v => (hi.load v).trans hi.rate) hi.small⟩

def Subrule (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (R : Retained V) :=
  R.sites ⊆ D.foot q ∧ R.keys ⊆ (S.full D q).keys

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem sub_full (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) : S.Subrule D q (S.full D q) :=
  ⟨Subset.rfl,Subset.rfl⟩

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem sub_keep (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :
    S.Subrule D q (S.keep D a q) := ⟨keep_sites,keep_keys⟩

def factorAt (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (q : Item Ω) (R : Retained V) :=
  R.factor D P (S.corrections D B W P) T N q

def leftover (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (q : Item Ω) (R : Retained V) :=
  R.remainder D P (S.corrections D B W P) T N q

namespace Smooth
variable (hi : S.Smooth D B W Λ T A N p θ)
include hi

theorem range (hr : S.Subrule D q R) (x : Proposals Ω) :
    0 ≤ S.factorAt D B W (independent Λ) T N q R x ∧
      S.factorAt D B W (independent Λ) T N q R x ≤ 3 :=
  Retained.factor_range (hi.toPrepared.floor hr.2 hr.1) T N x

theorem expectation (hr : S.Subrule D q R) :
    1 ≤ (independent Λ).mean (S.factorAt D B W (independent Λ) T N q R) ∧
      (independent Λ).mean (S.factorAt D B W (independent Λ) T N q R) ≤
        1 + 3 * (p * trialRate N 2000) :=
  Retained.factor_mean (hi.toPrepared.floor hr.2 hr.1) (hi.rare q.1)

theorem deviation (hr : S.Subrule D q R) (x : Proposals Ω) :
    |S.factorAt D B W (independent Λ) T N q R x - 1| ≤
      9 * D.tally (independent Λ) (S.listVector D B W q) x :=
  ((hi.toPrepared.dominates q).subset hr.1 hr.2).tally_error (hi.toPrepared.floor hr.2 hr.1)
    (hi.toPrepared.list_nn q) (D.mix_range _ _ _ _) x

theorem residual (hr : S.Subrule D q R) :
    (independent Λ).mean (fun x => S.leftover D B W (independent Λ) T N q R x ^ 2) ≤
      p * trialRate N 1950 :=
  (Retained.mean_residual (hi.toPrepared.floor hr.2 hr.1) (hi.rare q.1)
    (hi.toPrepared.mean_error hr.2 hr.1)).trans
      (factor_residual hi.size.large hi.intensity hi.rate hi.small)

end Smooth
end Scheme

end LinearCycles.ListChoice
end
