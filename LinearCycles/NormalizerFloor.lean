module

public import LinearCycles.PreparedRound

/-! The mean of the full influence bound controls normalization for every omission rule. In particular all the denominators are positive before any deletion. -/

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
namespace Prepared
variable (hrd : S.Prepared D B W Λ A N p θ)
include hrd

omit [DecidableEq I] in
theorem list_nn (q : Item Ω) : ∀ v, 0 ≤ S.listVector D B W q v :=
  Scheme.list_nn hrd.geo.order hrd.board hrd.weight _ _

theorem expected_list (q : Item Ω) :
    (independent Λ).mean (D.tally (independent Λ) (S.listVector D B W q)) ≤ 2*θ*(N:ℝ)^2 :=
  (tally_expectation (hrd.list_nn q) hrd.load).trans
    (mul_le_mul_of_nonneg_left (hrd.list_mass q) (mul_nonneg (by norm_num) hrd.intensity))

theorem small_mean (q : Item Ω) :
    (independent Λ).mean (D.tally (independent Λ) (S.listVector D B W q)) ≤ 1/6 :=
  (hrd.expected_list q).trans (hrd.size.total hrd.rate hrd.small)

theorem dominates (q : Item Ω) :
    (S.full D q).Dominated D q (S.corrections D B W (independent Λ))
      (D.tally (independent Λ) (S.listVector D B W q)) :=
  list_dominates hrd.geo.order hrd.board hrd.weight _ _ q

theorem floor (hk : R.keys ⊆ (S.full D q).keys) (hs : R.sites ⊆ D.foot q) :
    2/3 ≤ R.normalizer D q (independent Λ) (S.corrections D B W (independent Λ)) :=
  ((hrd.dominates q).subset hs hk).floor (hrd.small_mean _)

theorem mean_error (hk : R.keys ⊆ (S.full D q).keys) (hs : R.sites ⊆ D.foot q) :
    |R.normalizer D q (independent Λ) (S.corrections D B W (independent Λ)) - 1| ≤
      4*θ*(N:ℝ)^2 := by
  refine (((hrd.dominates q).subset hs hk).mean _).trans ?_
  linarith only [hrd.expected_list q]

theorem full_floor (q : Item Ω) :
    2/3 ≤ (S.full D q).normalizer D q (independent Λ) (S.corrections D B W (independent Λ)) :=
  hrd.floor Subset.rfl Subset.rfl

theorem keep_floor (a : V × V) (q : Item Ω) :
    2/3 ≤ (S.keep D a q).normalizer D q (independent Λ) (S.corrections D B W (independent Λ)) :=
  hrd.floor keep_keys keep_sites

theorem residual (ha : S.valid a) :
    (independent Λ).mean (fun x =>
      ((independent Λ).center (S.lastInput D B W (independent Λ) a) x)^2) ≤ p * trialRate N 2000 := by
  rw [Law.center_square]
  exact (sub_le_self _ (sq_nonneg _)).trans (hrd.distant_second ha)

end Prepared
end Scheme

end LinearCycles.ListChoice
end
