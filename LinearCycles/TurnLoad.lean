module

public import LinearCycles.SamplePartners

/-! The load of a turn vanishes unless both arcs are sampled. Summing incident loads over arcs counts every contributing turn twice. -/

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

def load (Z : Finset V) (W : Kernel V) (T : Triple V) (f : A → ℝ) (x : Draw X A) (q : Turn V) :=
  Paths.extend f (record Z W T q x)

def incident (Z : Finset V) (W : Kernel V) (T : Triple V) (f : A → ℝ)
    (x : Draw X A) (b : Arc V) := inc b (load Z W T f x)

omit [Fintype V] [Fintype A] in
theorem load_nn (hf : ∀ z, 0 ≤ f z) : 0 ≤ load Z W T f x q := by
  unfold load
  cases record Z W T q x with
  | none => exact le_rfl
  | some z => exact hf z

omit [Fintype V] [Fintype A] in
theorem load_off (hl : ¬Legal Z W q) : load Z W T f x q = 0 := by
  simp [load,record,hl,Paths.extend]

omit [Fintype V] [Fintype A] in
theorem loaded (hl : load Z W T f x q ≠ 0) :
    Legal Z W q ∧ taken x q.1 = 1 ∧ taken x q.2 = 1 := by
  unfold load record pick at hl
  split at hl <;> [skip; exact (hl rfl).elim]
  next he =>
    split at hl <;> [skip; exact (hl rfl).elim]
    next h₁ =>
      split at hl <;> [skip; exact (hl rfl).elim]
      next h₂ => exact ⟨he,ite_eq_left h₁,ite_eq_left h₂⟩

omit [Fintype A] in
theorem incident_sum (Z : Finset V) (W : Kernel V) (T : Triple V) (f : A → ℝ) (x : Draw X A) :
    (∑ b, incident Z W T f x b) = 2*∑ q, load Z W T f x q := by
  simp only [incident,inc,Finset.sum_filter]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases hl : load Z W T f x q = 0
  · simp [hl]
  rw [← Finset.sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  simp [ends,(loaded hl).1.2.2.2]

omit [Fintype A] in
theorem incident_empty (hb : taken x b = 0) : incident Z W T f x b = 0 := by
  refine sum_eq_zero fun q hq => ?_
  by_contra hl
  obtain ⟨_,h₁,h₂⟩ := loaded hl
  rcases (ends_pair q b).mp (mem_filter.mp hq).2 with rfl|rfl <;> linarith

omit [Fintype A] in
theorem incident_sites (Z : Finset V) (W : Kernel V) (T : Triple V) (F : A → V → ℝ)
    (x : Draw X A) (b : Arc V) :
    ∑ v, incident Z W T (fun z => F z v) x b =
      incident Z W T (fun z => ∑ v, F z v) x b := by
  unfold incident inc load
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  cases record Z W T q x <;> simp [Paths.extend]

end LinearCycles.Sampling
end
