module

public import LinearCycles.TurnLoad

/-! A bound on each turn gives a bound on its contribution to an arc in terms of sampled partners. Reveal one prescribed arc against otherwise fresh draws. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}

omit [Fintype V] [Fintype A] in
theorem load_partner (hL : 0 ≤ L) (hf : ∀ z, f z ≤ L) :
    load Z W T f x q ≤ L * taken x (opposite b q) := by
  by_cases hl : load Z W T f x q = 0
  · rw [hl]
    exact mul_nonneg hL (taken_limits _ _).1
  have ha : taken x (opposite b q) = 1 := by
    unfold opposite
    split <;> [exact (loaded hl).2.2; exact (loaded hl).2.1]
  rw [ha,mul_one]
  unfold load
  cases record Z W T q x with
  | none => exact hL
  | some z => exact hf z

omit [Fintype A] in
theorem incident_cap (hL : 0 ≤ L) (hn : ∀ z, 0 ≤ f z) (hf : ∀ z, f z ≤ L) :
    incident Z W T f x b ≤
      L*((∑ k ∈ Z, taken x (b.2,k)) + ∑ k ∈ Z, taken x (k,b.1)) := by
  refine (inc_cost b (fun _ => load_nn hn)
    (fun q => mul_nonneg hL (taken_limits x (opposite b q)).1)
    (fun _ => load_partner hL hf) (fun _ => load_off (Z := Z) (W := W))).trans_eq ?_
  have ho (i : V) : opposite b ((i,b.1),b) = (i,b.1) := by
    simp [opposite]
    exact fun h => h.symm
  simp only [ho,mul_add,Finset.mul_sum]
  simp [opposite]

def blank (X : Digraph V) (A : Type) : Draw X A := by
  intro i
  cases i with
  | inl _ => exact (none : Choice X)
  | inr _ => exact (fun _ : V × V => (none : Option A))

omit [Fintype V] [Fintype A] in
theorem blank_sparse (Z : Finset V) (hd : 0 ≤ d) : sparse Z d (blank X A) := by
  have he (b : Arc V) : taken (blank X A) b = 0 := by
    unfold taken
    apply ite_eq_right
    rintro ⟨j,v,g,h⟩
    cases h
  intro v
  simp [he,hd]

def atArc (b : Arc V) (u : Choice X) : Law (Draw X A) :=
  reveal (sample P a) {.inl b} (Function.update (blank X A) (.inl b) u)

theorem atArc_mean (b : Arc V) (g : Draw X A → ℝ) :
    (arcLaw X a b).mean (fun u => (atArc P a b u).mean g) =
      (independent (sample P a)).mean g := by
  have he := tower (sample P a) ∅ (blank X A) (.inl b) (notMem_empty _) g
  rw [reveal_empty] at he
  exact he

variable (h : Frame X r K D τ m T E Z) (a₀ : Rates p (joint T Z o))
include h
theorem atArc_cap (W : Kernel V) (hd : 1 ≤ p*m) (hL : 0 ≤ L) (hn : ∀ z, 0 ≤ f z)
    (hf : ∀ z, f z ≤ L) (b : Arc V) (u : Choice X) :
    (atArc P a₀ b u).mean (fun x => incident Z W T f x b) ≤ L*(20*(p*m)) := by
  refine (Law.mono _ (fun _ => incident_cap hL hn hf)).trans ?_
  rw [Law.scale]
  have he := forecast P h a₀ hd (blank_sparse (A := A) (X := X) Z (zero_le_one.trans hd))
    ({Sum.inl b} : Finset (Coordinate V)) (.inl b) u b
  unfold atArc
  exact mul_le_mul_of_nonneg_left he hL

end LinearCycles.Sampling
end
