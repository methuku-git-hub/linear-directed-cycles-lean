module

public import LinearCycles.RoundSample

/-! Convert estimates on coordinate changes from inactivity into the simultaneous upper-tail tests for the two costs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}
variable {D : Lists I V Ω} {i j : I} {v z : V} {s t : State I V Ω}
    {T : I → V → ℝ} {τ : I → ℝ} {c ε u : ℝ} {g : Gauge V}
variable [Fintype V] (h : Window N p c ε) (ht : D.Pins T N)
  (hs : D.Principal T g N p c ε k s) (hp : Protected T p N k s τ)
  (hk : goal N / 2 ≤ phase N p k)
variable {x : ∀ i, Option (Ω i)} {C : Finset I} {f : ∀ i, Ω i} {H : Finset (I × I)}
variable {L : Places I V} (hl : L.Located D N) {ha : D.Trial s p}

def precision (N : ℕ) (p : ℝ) := p / (N:ℝ)^100

def costPass (P : ∀ i, Law (Option (Ω i))) (N : ℕ) (p : ℝ)
    (A : (∀ i, Option (Ω i)) → ℝ) (x : ∀ i, Option (Ω i)) :=
  A x ≤ (independent P).mean A + precision N p

def FromRest (A : (∀ i, Option (Ω i)) → ℝ) (f : ∀ i, Option (Ω i) → ℝ) :=
  ∀ i x a, |A (Function.update x i a) - A (Function.update x i none)| ≤ f i a

omit [Fintype I] [Fintype V] [∀ i, Fintype (Ω i)] in
theorem FromRest.oscillates {A : (∀ i, Option (Ω i)) → ℝ} {f : ∀ i, Option (Ω i) → ℝ}
    (hr : FromRest A f) : Oscillates A f := by
  intro i x a b
  refine (abs_sub_le _ (A (Function.update x i none)) _).trans
    (add_le_add (hr i x a) ?_)
  rw [abs_sub_comm]
  exact hr i x b

structure CostControl (P : ∀ i, Law (Option (Ω i))) (N : ℕ) (p : ℝ)
    (S : Finset I) (A : (∀ i, Option (Ω i)) → ℝ) : Prop where
  localizes : DependsOn P S A
  changes : ∃ f b E, FromRest A f ∧ (∀ i a, f i a ≤ b) ∧ 0 < b ∧
    (∑ i, (P i).mean (f i)) ≤ E ∧ 0 ≤ E ∧
    exponent N * (4*(2*b*E+b*precision N p)) ≤ (precision N p)^2

omit [Fintype V] in
theorem CostControl.reliable {P : ∀ i, Law (Option (Ω i))} {S : Finset I}
    {A : (∀ i, Option (Ω i)) → ℝ} (ha : CostControl P N p S A)
    (hn : 0 < (N:ℝ)) (hp : 0 < p) :
    Reliable P S (exponent N) (costPass P N p A) := by
  refine ⟨fun x y hx hy he => by unfold costPass; rw [ha.localizes x y hx hy he],?_⟩
  obtain ⟨f,b,E,hf,hb,hr,he,hn',hh⟩ := ha.changes
  have ht : 0 < precision N p := by unfold precision; positivity
  have h₁ := osc_tail P hf.oscillates hb hr (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*b)) (by positivity) ht
  refine le_trans ?_ (h₁.trans (exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ (by positivity)).mpr hh))))
  refine Law.mono _ fun x => ?_
  split
  next hx => rw [ite_eq_left (lt_of_not_ge hx).le]
  split <;> norm_num

end Lists

end LinearCycles.ListChoice
end
