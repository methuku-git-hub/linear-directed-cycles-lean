module

public import LinearCycles.GuardActual

/-! Choose one witness on each list through a fixed root, regardless of multiplicity. The same choice is used for every marking in both disclosures. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}
variable {d J₀ : ℕ} {v : V} {g f : T → ℝ}

def witness (F : Sites.Family T (Place p) V) (v : V) (o : T) : Place p :=
  if hv : visits F v o then Classical.choose hv else (0,0)

theorem witness_at (hv : visits F v o) :
    witness F v o ∈ F.slots ∧ F.visit o (witness F v o) = v := by
  rw [witness,dite_eq_left hv]
  exact Classical.choose_spec hv

def rooted (F : Sites.Family T (Place p) V) (v : V) (N : ℕ) (o : T) :=
  F.deep.filter (fun a => far (spacing N) a.1 (witness F v o).1)

theorem rooted_sub (F : Sites.Family T (Place p) V) (v : V) (N : ℕ) (o : T) :
    rooted F v N o ⊆ F.deep := filter_subset _ _

theorem witness_apart
    (ha : (guardSlots F (rooted F v N) o).valid (spacing N) B₀) :
    awayFrom B₀ (fun m => m.1.1) (spacing N) (witness F v o).1 :=
  fun m hm => (mem_filter.mp (ha.1 m hm).1).2

def omitted (F : Sites.Family T (Place p) V) (v : V) (N : ℕ) (o : T) :=
  (guardSlots F (fun _ => F.deep) o).window (spacing N) (witness F v o)

theorem omitted_size (hs : WindowScale p.radius N) (F : Sites.Family T (Place p) V)
    (v : V) (o : T) : (omitted F v N o).card ≤ windowSize p.radius N :=
  slots_window hs _ (fun _ => rfl) _

theorem root_window (F : Sites.Family T (Place p) V) (v : V) (N : ℕ) (o : T) :
    ∀ y ∈ F.deep, y ∈ rooted F v N o ∨ y ∈ omitted F v N o := by
  intro a ha
  by_cases h : far (spacing N) a.1 (witness F v o).1
  · exact Or.inl (mem_filter.mpr ⟨ha,h⟩)
  exact Or.inr (mem_filter.mpr ⟨ha,h⟩)

def missing {α : Type} (U W : Finset α) := (U \ W).card

theorem rooted_ends (h : F.Prepared (p.radius+3) D₂ N) (hs : WindowScale p.radius N)
    (v : V) (o : T) :
    missing F.slots (rooted F v N o) ≤ 2*windowSize p.radius N := by
  let : DecidableEq (Place p) := fun _ _ => Classical.propDecidable _
  have hi : F.slots \ rooted F v N o ⊆ (F.slots \ F.deep) ∪ omitted F v N o := by
    intro a ha
    obtain ⟨hh,he⟩ := mem_sdiff.mp ha
    by_cases hu : a ∈ F.deep
    · exact mem_union_right _ ((root_window F v N o a hu).resolve_left he)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hh,hu⟩)
  rw [two_mul]
  refine le_trans (b := ((F.slots \ F.deep) ∪ omitted F v N o).card) ?_
    ((card_union_le _ _).trans (Nat.add_le_add (h.ends.trans ?_) (omitted_size hs F v o)))
  · exact card_le_card hi
  exact Nat.mul_le_mul_right _ (by omega)

end LinearCycles.Guards
end
