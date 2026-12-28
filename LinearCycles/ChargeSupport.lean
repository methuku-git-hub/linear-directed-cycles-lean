module

public import LinearCycles.PaidTour

/-! Two types of charges, on single failed turns and on ordered pairs
of intersecting turns with four distinct sampled arcs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

def ends (q : Turn V) : Finset (Arc V) := {q.1,q.2}

def vars : TestId V → Finset (Arc V)
  | .inl q => ends q
  | .inr p => ends p.1 ∪ ends p.2

def close (X : Digraph V) (r : ℕ) (i : TestId V) :=
  ∀ e ∈ vars i, ∀ f ∈ vars i, ReachWithin (undirected X) (40*r) e.1 f.1

def extent (X : Digraph V) (r : ℕ) (i : TestId V) :=
  if close X r i then vars i else ∅

omit [Fintype V] in
theorem ends_pair (q : Turn V) (e : Arc V) :
    e ∈ ends q ↔ e = q.1 ∨ e = q.2 := by simp [ends]

omit [Fintype V] in
theorem extent_size (X : Digraph V) (r : ℕ) (i : TestId V) : (extent X r i).card ≤ 4 := by
  have he (q : Turn V) : (ends q).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  unfold extent
  split
  · cases i with
    | inl q => exact (he q).trans (by decide)
    | inr p => exact (card_union_le _ _).trans (Nat.add_le_add (he _) (he _))
  simp

omit [Fintype V] in
theorem extent_short (X : Digraph V) (r : ℕ) : Short X r (extent X r) := by
  intro i
  unfold extent
  split
  next h => exact h
  simp

def Legal (Z : Finset V) (W : Kernel V) (q : Turn V) : Prop :=
  q.1 ∈ arcs Z W ∧ q.2 ∈ arcs Z W ∧ q.2.1 = q.1.2 ∧ q.1 ≠ q.2

variable (C : Bool → ∀ e, Ω e → Prop)
  (y : (∀ e, Ω e) → Arc V → V)
  (s : (∀ e, Ω e) → Arc V → Arc V → Set V)

def live (Z : Finset V) (W : Kernel V) (x : ∀ e, Ω e) (q : Turn V) :=
  Legal Z W q ∧ (∃ d, C d q.1 (x q.1)) ∧ ∃ d, C d q.2 (x q.2)

def prices (X : Digraph V) (Z : Finset V) (W : Kernel V) (d : ℝ) (x : ∀ e, Ω e) :
    TestId V → ℝ
  | .inl q => if live C Z W x q ∧ failed X (y x) (s x) q then 10^6/d else 0
  | .inr p => if live C Z W x p.1 ∧ live C Z W x p.2 ∧ meets (s x) p.1 p.2
      then 10^12/d^2 else 0

def charge (X : Digraph V) (r : ℕ) (Z : Finset V) (W : Kernel V) (d : ℝ)
    (i : TestId V) (x : ∀ e, Ω e) :=
  if close X r i then prices C y s X Z W d x i else 0

omit [Fintype V] in
theorem charge_pos {d : ℝ} (hd : 0 < d) (i : TestId V) (x : ∀ e, Ω e) :
    0 ≤ charge C y s X r Z W d i x := by
  unfold charge
  split
  · cases i <;> unfold prices <;> split <;> positivity
  exact le_rfl

structure LocalWalk (X : Digraph V) (r : ℕ) : Prop where
  point : ∀ (x x' : ∀ e, Ω e) e, x e = x' e → y x e = y x' e
  sites : ∀ (x x' : ∀ e, Ω e) e f, x e = x' e → x f = x' f → s x e f = s x' e f
  limit : ∀ x e f v, v ∈ s x e f →
    ReachWithin (undirected X) (20*r) e.1 v ∧ ReachWithin (undirected X) (20*r) f.1 v

end LinearCycles.Tests
end
