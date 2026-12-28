module

public import LinearCycles.RootJoint

/-! Derive the numerical controls for all the sampled configurations from their individual tests, and then the two aggregate inequalities from the stopped tests. -/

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
namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (H : Events P Z) (H' : Events P' Z')
variable {W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) 1}
    (h : Families U₀ F Y₀ N) (he : Exponents J₀ d D₂ F₀)
    (hw : ∀ k, StrongStart F₀ d (W k))
    (hx : ∀ k, s.passed (hw k).toStarts.ready x)
    (hx' : ∀ k, s'.passed (s.after_ready (hw k).toStarts (hx k)) x')

include he hx
omit [Fintype Z] in
theorem first_minor : minor E J n F₀ d W x :=
  fun _ hj A k => s.first_strong he (hw k) (hx k) hj.le A

include hx' in
omit [Fintype Z] [Fintype Z'] in
theorem second_minor (idx : Z' → Z) : minor E' J' n' F₀ d (s.incoming W x idx) x' :=
  fun _ hj A k => s.second_strong s' he (hw (idx k)) (hx _) (hx' _) hj.le A

theorem first_test (hd : δ ≤ 1/10) (ha : ∀ A, average H F₀ W A ≤ (N:ℝ)^4)
    (hp : partners H J n N x)
    (ht : ∀ A, ¬ s.badSum h H W (one_le_exp_iff.mpr (by norm_num)) d J₀ A x) :
    s.firstPassed H W J₀ x :=
  s.sum_bound h H W (one_le_exp_iff.mpr (by norm_num)) hd (fits H s.scale.large ha J₀) hp (s.first_minor he hw hx) ht

include hx' in
theorem second_test (hd' : δ' ≤ 1/10) (ha : ∀ A, average H F₀ W A ≤ (N:ℝ)^4)
    (hl : linked H H' x idx M) (hm : 0 ≤ M) (hn : M ≤ (N:ℝ)^100)
    (hu : s.firstPassed H W J₀ x) (hp : partners H' J' n' N x')
    (ht : ∀ A, ¬ s'.badSum (h.reindex idx) H' (s.incoming W x idx) s.incoming_charge d J₀ A x') :
    s'.firstPassed H' (s.incoming W x idx) J₀ x' :=
  s'.sum_bound (h.reindex idx) H' _ s.incoming_charge hd'
    (s.incoming_enough H H' hl hm hn ha hu) hp (s.second_minor s' he hw hx hx' idx) ht

end Stage

end LinearCycles.Guards
end
