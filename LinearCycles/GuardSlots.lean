module

public import LinearCycles.GuardSet
public import LinearCycles.MarkPositions

/-! A term's initially tested slots omit the ends and, for a rooted term, the window of its chosen witness. Every remaining hit gives a legal additional mark. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {A B : Finset (I × V)} {a c : I} {v : V} {m : I × V} {z : ν}
variable {J : ℕ → ι} {x : ∀ i, Ω i}

structure Slots (I V : Type) where
  active : Finset I
  pos : I → ℕ
  label : I → V

def far (D i j : ℕ) := i + D ≤ j ∨ j + D ≤ i

namespace Slots
variable (Q : Slots I V)

def valid (D : ℕ) (A : Finset (I × V)) :=
  (∀ m ∈ A, m.1 ∈ Q.active ∧ Q.label m.1 = m.2) ∧
  Pieces.Apart A (fun m => Q.pos m.1) D

def tested (D : ℕ) (A : Finset (I × V)) :=
  Q.active.filter (fun a => ∀ m ∈ A, far D (Q.pos a) (Q.pos m.1))

def sites (D : ℕ) (A : Finset (I × V)) := (Q.tested D A).image Q.label
def window (D : ℕ) (a : I) := Q.active.filter (fun c => ¬far D (Q.pos c) (Q.pos a))

def bounded (D K : ℕ) := ∀ a, (Q.window D a).card ≤ K

theorem sites_size (D : ℕ) (A : Finset (I × V)) :
    (Q.sites D A).card ≤ Q.active.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem fewer (h : A ⊆ B) (D : ℕ) : Q.sites D B ⊆ Q.sites D A := by
  refine image_subset_image ?_
  intro a ha
  obtain ⟨hh,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hh,fun m hm => he m (h hm)⟩

theorem cover (D : ℕ) (A : Finset (I × V)) (m : I × V) :
    ∀ v ∈ Q.sites D A, v ∈ Q.sites D (insert m A) ∨ v ∈ (Q.window D m.1).image Q.label := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨hu,he⟩ := mem_filter.mp ha
  by_cases hh : far D (Q.pos a) (Q.pos m.1)
  · refine Or.inl (mem_image.mpr ⟨a,mem_filter.mpr ⟨hu,?_⟩,rfl⟩)
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact hh
    exact he _ h
  exact Or.inr (mem_image.mpr ⟨a,mem_filter.mpr ⟨hu,hh⟩,rfl⟩)

theorem new_mark (hd : 1 ≤ D) (ha : a ∈ Q.tested D A) : (a,Q.label a) ∉ A := by
  intro h
  have he := (mem_filter.mp ha).2 _ h
  simp only [far] at he
  omega

theorem extend (h : Q.valid D A) (ha : a ∈ Q.tested D A) :
    Q.valid D (insert (a,Q.label a) A) := by
  obtain ⟨hu,he⟩ := mem_filter.mp ha
  constructor
  · intro m hm
    rcases mem_insert.mp hm with rfl|hm
    · exact ⟨hu,rfl⟩
    exact h.1 _ hm
  intro k hk m hm hn
  rcases mem_insert.mp hk with rfl|hk <;> rcases mem_insert.mp hm with rfl|hm
  · exact False.elim (hn rfl)
  · exact he m hm
  · exact Or.symm (he k hk)
  exact h.2 k hk m hm hn

end Slots

end LinearCycles.Guards
end
