module

public import LinearCycles.WeightedSquare

/-! Split the masked total into the old share, signal, centered tail, normalization remainder and the lost rows of active families. -/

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


def activeMass (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (a : V × V) (x : Proposals Ω) :=
  ∑ i, S.familyWeight D B W a i * onBit (x i)

def activePart (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (a : V × V) (x : Proposals Ω) :=
  ∑ q ∈ S.rows D a, S.tangent D B W a q *
    (S.factorAt D B W P T N q (S.keep D a q) x * onBit (x q.1))

def leftoverSum (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (a : V × V) (x : Proposals Ω) :=
  ∑ q ∈ S.rows D a, S.tangent D B W a q * S.leftover D B W P T N q (S.keep D a q) x

omit [Fintype V]

theorem activeMass_eq (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (a : V × V) (x : Proposals Ω) :
    S.activeMass D B W a x = ∑ q ∈ S.rows D a, S.tangent D B W a q * onBit (x q.1) := by
  simpa only [activeMass,familyWeight,mul_comm] using weighted_total (S.rows D a)
    (S.tangent D B W a) (fun i => onBit (x i))

theorem Ordered.mask_split (ho : S.Ordered) (hv : S.valid a) (D : Lists I V Ω)
    (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ)
    (x : Proposals Ω) :
    S.maskedSum D B W P T N a x - S.share D B W a - S.signalSum D B W P a x =
      P.center (S.lastInput D B W P a) x + S.leftoverSum D B W P T N a x -
        S.activePart D B W P T N a x := by
  rw [← S.tangent_total,← ho.residual hv D B W P x,signalSum]
  have he :
      S.maskedSum D B W P T N a x - S.mass D a (S.tangent D B W a) =
        (∑ q ∈ S.rows D a, S.tangent D B W a q *
          (S.rawAt D B W P a q x - (S.keep D a q).normalizer D q P (S.corrections D B W P))) +
          S.leftoverSum D B W P T N a x - S.activePart D B W P T N a x := by
    unfold maskedSum mass leftoverSum activePart
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [mask_eq]
    unfold leftover Retained.remainder rawAt factorAt
    ring
  rw [he]
  ring

end Scheme

end LinearCycles.ListChoice
end
