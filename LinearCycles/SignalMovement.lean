module

public import LinearCycles.MaskedMovement

/-! For the sum of the changes of all signals of a test only the last intermediate numerator matters. No factor counting the intervals occurs. -/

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

variable (ho : S.Ordered) (hk : R.keys ⊆ (S.full D q).keys)
    (hm : 2/3 ≤ R.normalizer D q P (S.corrections D B W P))
variable [Fintype V] (ht : D.Pins T N) (hn : 0 < (N:ℝ))
    (hb : B.Admissible) (hw : ∀ q, 0 ≤ W q)

def boundaryValue (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (a : V × V) (q : Item Ω) (x : Proposals Ω) :=
  (S.stage D a q S.height).numerator D q (S.corrections D B W P x) x

def signalSum (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (a : V × V) (x : Proposals Ω) :=
  ∑ h ∈ S.steps a, (S.newSignal D B W P x a h - B.signal a h)

def exposureSum (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (T : I → V → ℝ) (N : ℕ) (a : V × V) (i : I) (o : Option (Ω i)) :=
  ∑ q ∈ S.rows D a, S.tangent D B W a q * S.sensitivity D T N q i o

include ho

omit [Fintype V] in
theorem boundary_sum (ha : S.valid a) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (x : Proposals Ω) :
    (∑ h ∈ S.steps a, S.inputs D B W P ⟨a,h⟩ x) =
      ∑ q ∈ S.rows D a, S.tangent D B W a q * (S.boundaryValue D B W P a q x - 1) := by
  have hh := eq_sub_of_add_eq (ho.weighted ha D B W P x)
  rw [hh,lastInput,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sub,tailChange,rawAt,boundaryValue]
  ring

omit [Fintype V] in
theorem signal_diff (ha : S.valid a) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (x y : Proposals Ω) :
    S.signalSum D B W P a x - S.signalSum D B W P a y =
      ∑ q ∈ S.rows D a, S.tangent D B W a q *
        (S.boundaryValue D B W P a q x - S.boundaryValue D B W P a q y) := by
  simp only [signalSum,newSignal,nextSignal,add_sub_cancel_left,Law.center,← sum_sub_distrib,
    sub_sub_sub_cancel_right]
  rw [sum_sub_distrib,boundary_sum ho ha,boundary_sum ho ha,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [← mul_sub,sub_sub_sub_cancel_right]

include hb hw ht hn in
theorem signal_jump (ha : S.valid a) (P : Law (Proposals Ω)) :
    FromRest (S.signalSum D B W P a) (fun i o => 2 * S.exposureSum D B W T N a i o) := by
  intro i x o
  dsimp only
  rw [signal_diff ho ha,exposureSum,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  rw [abs_mul,abs_of_nonneg (tangent_nn hb hw S D a q),mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (tangent_nn hb hw S D a q)
  have hk := ((S.keep_stage D a q S.height).2).trans keep_keys
  exact (ho.numerator_jump hk B W P i x o).trans
    (mul_le_mul_of_nonneg_left (flag_le ht hn S q i o) (by norm_num))

end Scheme

end LinearCycles.ListChoice
end
