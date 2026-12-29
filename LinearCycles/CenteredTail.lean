module

public import LinearCycles.StageSum

/-! The centered changes recorded by one test telescope, leaving exactly the centered last insertion from beyond the horizon. -/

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
variable {G' : Key V → Proposals Ω → ℝ} {r' : Key V → ℝ}

def corrections (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) := correction P B.signal (S.inputs D B W P)

def newSignal (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) := nextSignal P B.signal (S.inputs D B W P)

def lastInput (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (a : V × V) (x : Proposals Ω) :=
  ∑ q ∈ S.rows D a, S.tangent D B W a q * S.tailChange D a q (S.corrections D B W P x) x

def rawAt (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (a : V × V) (q : Item Ω) (x : Proposals Ω) :=
  (S.keep D a q).numerator D q (S.corrections D B W P x) x

theorem Ordered.weighted (ho : S.Ordered) (ha : S.valid a) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (P : Law (Proposals Ω)) (x : Proposals Ω) :
    (∑ h ∈ S.steps a, S.inputs D B W P ⟨a,h⟩ x) + S.lastInput D B W P a x =
      ∑ q ∈ S.rows D a, S.tangent D B W a q * (S.rawAt D B W P a q x - 1) := by
  have hh : (∑ h ∈ S.steps a, S.inputs D B W P ⟨a,h⟩ x) =
      ∑ h ∈ S.steps a, ∑ q ∈ S.rows D a, S.tangent D B W a q *
        S.added D ⟨a,h⟩ q (S.corrections D B W P x) x := by
    refine sum_congr rfl fun h he => ?_
    exact congrFun (ho.inputs_eq (ι := ⟨a,h⟩) ⟨ha,he⟩ D B W P) x
  rw [hh,sum_comm,lastInput,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum,← mul_add,ho.telescope ha]
  rfl

theorem Ordered.residual (ho : S.Ordered) (ha : S.valid a) (D : Lists I V Ω) (B : Board V)
    (W : Item Ω → ℝ) (P : Law (Proposals Ω)) (x : Proposals Ω) :
    (∑ q ∈ S.rows D a, S.tangent D B W a q *
        (S.rawAt D B W P a q x - (S.keep D a q).normalizer D q P (S.corrections D B W P))) -
      (∑ h ∈ S.steps a, (S.newSignal D B W P x a h - B.signal a h)) =
      P.center (S.lastInput D B W P a) x := by
  have he := congrArg (fun f => P.center f x) (funext (ho.weighted ha D B W P))
  rw [P.center_add,P.center_sum,P.center_sum] at he
  simp only [P.center_scale,P.center_sub_one] at he
  simp only [newSignal,nextSignal,add_sub_cancel_left]
  exact sub_eq_of_eq_add' he.symm

theorem Ordered.residual_square (ho : S.Ordered) (ha : S.valid a) (D : Lists I V Ω)
    (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω)) :
    P.mean (fun x => ((∑ q ∈ S.rows D a, S.tangent D B W a q *
        (S.rawAt D B W P a q x - (S.keep D a q).normalizer D q P (S.corrections D B W P))) -
      (∑ h ∈ S.steps a, (S.newSignal D B W P x a h - B.signal a h)))^2) ≤
        P.mean (fun x => (S.lastInput D B W P a x)^2) := by
  simp only [ho.residual ha,P.center_square]
  exact sub_le_self _ (sq_nonneg _)

end Scheme

end LinearCycles.ListChoice
end
