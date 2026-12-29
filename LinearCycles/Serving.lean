module

public import LinearCycles.ElapsedBudget

/-! A matched sample fixes the accepted families and lists. Deleting all other hits suffices for the deterministic extension and the next accounts. -/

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

def conflict (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (N : ℕ)
    (p : ℝ) (τ : I → ℝ) := D.clashes T (p^4) (heavyCut N) (D.forbidden s T (p^4) τ)

def served (x : ∀ i, Option (Ω i)) (H : Finset (I × I)) :=
  active x \ Rejection.covered H

structure Drawn (h : D.Trial s p) (T : I → V → ℝ) (N : ℕ) (τ : I → ℝ)
    (x : ∀ i, Option (Ω i)) (H : Finset (I × I)) (f : ∀ i, Ω i) : Prop where
  support : (independent h.law).mass x ≠ 0
  matching : Rejection.Matching (fun e => D.conflict s T N p τ e x) H
  kept : D.Survivors T (p^4) (heavyCut N) (D.forbidden s T (p^4) τ) x (served x H)
  names : ∀ l ∈ active x, x l = some (f l)

structure SmallCharges (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (N : ℕ)
    (p : ℝ) (x : ∀ i, Option (Ω i)) : Prop where
  light : ∀ i ∈ s.waiting, within (D.light T (p^4) (heavyCut N) i) (allowance N/2) x
  fine : ∀ i ∈ s.waiting, within (D.tinyPay T (p^4) i) (p*fineRate N) x

structure Removed (D : Lists I V Ω) (s t : State I V Ω)
    (C : Finset I) (f : ∀ i, Ω i) : Prop where
  waiting : t.waiting = s.waiting \ C
  ends : t.past = s.past ∪ D.acceptedEnds C f
  support : ∀ j a, 0 < t.weight j a → 0 < s.weight j a
  erased : ∀ j ∈ t.waiting, ∀ a, 0 < t.weight j a → ∀ i ∈ C, ∀ v, ¬ D.hitAt j a i (f i) v

omit [Fintype V] in
theorem Trial.drawn [∀ i, Nonempty (Ω i)] (ha : D.Trial s p) (T : I → V → ℝ) (N : ℕ)
    (τ : I → ℝ) (hx : (independent ha.law).mass x ≠ 0) :
    ∃ H f, Drawn ha T N τ x H f := by
  obtain ⟨H,hh,hc⟩ := D.survivors T (p^4) (heavyCut N) (D.forbidden s T (p^4) τ) x
  obtain ⟨f,hf⟩ := names x
  exact ⟨H,f,hx,hh,hc,hf⟩

namespace Drawn
variable {ha : D.Trial s p} (hx : Drawn ha T N τ x H f)

include hx in
omit [Fintype V] in
theorem accepted (hr : D.Removed s t (served x H) f) : D.Acceptance s t (served x H) f := by
  refine ⟨fun _ hi => (ha.eligible hx.support hx.names (hx.kept.active hi)).1,hr.waiting,hr.ends,
    fun _ hi => (ha.eligible hx.support hx.names (hx.kept.active hi)).2,?_,hr.support,hr.erased⟩
  intro i hi j hj hn
  have hd := hx.kept.apart hi hj hn
  rw [hx.names i (hx.kept.active hi),hx.names j (hx.kept.active hj)] at hd
  exact hd

include hx ht hp in
theorem advance (hn : ChargeScale N) (hd : D.Short N)
    (hc : D.SmallCharges s T N p x) (hr : D.Removed s t (served x H) f) :
    D.Step s t ∧ Protected T p N (k+1) t (D.update s T (p^4) τ N x) :=
  ⟨(hx.accepted hr).step,hp.next ht hn hd hx.kept hx.names hr.waiting hr.ends hc.light hc.fine⟩

end Drawn
end Lists

end LinearCycles.ListChoice
end
