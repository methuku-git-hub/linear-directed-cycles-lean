module

public import LinearCycles.IncomingCosts

/-! Passing from the divided sum in the first experiment to an undivided or an offer-weighted sum in the second. Both disclosures may use different independent coordinates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {J : ℕ → ι} {x : ∀ i, Ω i} {c₀ : ℝ} {A : Finset (I × V)}
variable {E : Experiment P V ρ δ N} {Z : Type} {z : ν} {F₀ D₂ J₀ r : ℕ}
variable {d : ℕ}
variable {p : Plan} {T : Z → Type} [∀ k, Fintype (T k)]
  {F : ∀ k, Sites.Family (T k) (Place p) V} {Y₀ : ∀ k, T k → Finset (Place p)}
  {W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀}
  {U₀ : Finset (Place p)} {B₀ : Finset (Place p × V)} {k : Z}
variable [Fintype Z] {Z' : Type} [Fintype Z'] {idx : Z' → Z}
variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type} [∀ i, Fintype (Ω' i)]
  {P' : ∀ i, Law (Ω' i)} {ρ' δ' : ℝ} {E' : Experiment P' V ρ' δ' N}
  {J' : ℕ → ι'} {n' : ℕ} {x' : ∀ i, Ω' i}
omit [Fintype Z] [Fintype Z'] in
theorem Families.reindex (h : Families U₀ F Y₀ N) (idx : Z' → Z) :
    Families (T := fun l => T (idx l)) U₀ (fun l => F (idx l)) (fun l => Y₀ (idx l)) N :=
  ⟨h.size,fun _ => h.inside _,fun _ => h.active _⟩

namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (H : Events P Z) (H' : Events P' Z')

def firstPassed (s : Stage E p J n F₀ D₂) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀)
    (J₀ : ℕ) (x : ∀ i, Ω i) :=
  ∀ A, s.observed H W x A ≤ 2*average H F₀ W A + cutoff N (10*J₀)

include s in
theorem incoming_charge : 1*exp (2*(windowSize p.radius N:ℝ)*ρ) ≤ exp (1/4) := by
  rw [one_mul]
  exact s.scale.fee s.site

variable (hl : linked H H' x idx M) (hm : 0 ≤ M) (hn : M ≤ (N:ℝ)^100)
    (ha : ∀ A, average H F₀ W A ≤ (N:ℝ)^4) (hp : s.firstPassed H W J₀ x)
include hl hm hp

theorem incoming_price (A : Finset (Place p × V)) :
    2 * average H' F₀ (s.incoming W x idx) A + cutoff N (10*J₀) ≤
      secondPrice N J₀ M (average H F₀ W A) :=
  add_le_add (mul_le_mul_of_nonneg_left
    ((s.transfer H H' W hl A).trans (mul_le_mul_of_nonneg_left (hp A) hm)) (by norm_num)) le_rfl

include ha hn
theorem incoming_enough : enough H' F₀ J₀ (s.incoming W x idx) := by
  intro A
  exact (s.incoming_price H H' hl hm hp A).trans
    ((second_price s.scale.large (ha A) hm hn J₀).trans (half_le_self (by positivity)))

theorem incoming_upper (hq : s'.firstPassed H' (s.incoming W x idx) J₀ x')
    (A : Finset (Place p × V)) :
    s'.observed H' (s.incoming W x idx) x' A ≤ (N:ℝ)^110/2 :=
  (hq A).trans ((s.incoming_price H H' hl hm hp A).trans
    (second_price s.scale.large (ha A) hm hn J₀))

end Stage

end LinearCycles.Guards
end
