module

public import LinearCycles.RelevantOffer

/-! An irrelevant proposal leaves every intermediate numerator unchanged. For the strong numerator one only needs to exclude the nearby strong sites. -/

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
variable {x' : Proposals Ω}
variable {o : Option (Ω i)}


theorem Ordered.no_correction_change (ho : S.Ordered)
    (hu : ¬ S.closeOffer D q i o) (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω))
    (x : Proposals Ω) (hj : β ∈ (S.full D q).keys) :
    S.corrections D B W P (Function.update x i o) β =
      S.corrections D B W P (Function.update x i none) β :=
  (ho.local_values (full_keyed hj) (unseen hj hu x) B W P).2

theorem Ordered.no_hard_change (ho : S.Ordered) (hk : R.keys ⊆ (S.full D q).keys)
    (hu : ¬ S.closeOffer D q i o) (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω))
    (x : Proposals Ω) :
    R.hardValue D q (S.corrections D B W P (Function.update x i o)) (Function.update x i o) =
    R.hardValue D q (S.corrections D B W P (Function.update x i none)) (Function.update x i none) := by
  let f := S.corrections D B W P
  unfold Retained.hardValue
  rw [hard_same hu]
  have hh := Capped.raw_change R.keys (f (Function.update x i o))
    (f (Function.update x i none)) (R.hard D q (Function.update x i none))
  rw [sum_eq_zero (fun j hj => by
    unfold f
    rw [ho.no_correction_change hu B W P x (hk hj),sub_self,abs_zero]),mul_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

theorem Ordered.no_change (ho : S.Ordered) (hk : R.keys ⊆ (S.full D q).keys)
    (hu : ¬ S.relevant D q i o) (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω))
    (x : Proposals Ω) :
    R.numerator D q (S.corrections D B W P (Function.update x i o)) (Function.update x i o) =
    R.numerator D q (S.corrections D B W P (Function.update x i none)) (Function.update x i none) := by
  have hn : ¬ S.closeOffer D q i o := fun h => hu (.inl h)
  rw [numerator_eq (fun _ hj => ho.no_correction_change hn B W P x (hk hj))]
  unfold Retained.numerator
  rw [irrelevant_hit hu]

theorem Ordered.numerator_jump (ho : S.Ordered) (hk : R.keys ⊆ (S.full D q).keys)
    (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω)) :
    FromRest (fun x => R.numerator D q (S.corrections D B W P x) x)
      (fun i o => 2 * Law.flag (S.relevant D q i) o) := by
  intro i x o
  dsimp only
  by_cases hu : S.relevant D q i o
  · rw [Law.flag,ite_eq_left hu,mul_one]
    have hh (x : Proposals Ω) : 0 ≤ R.numerator D q (S.corrections D B W P x) x ∧
        R.numerator D q (S.corrections D B W P x) x ≤ 2 := Capped.raw_bounds _ _ _
    rw [abs_le]
    constructor <;> linarith only [hh (Function.update x i o),hh (Function.update x i none)]
  rw [ho.no_change hk hu,sub_self,abs_zero,Law.flag,ite_eq_right hu,mul_zero]

end Scheme

end LinearCycles.ListChoice
end
