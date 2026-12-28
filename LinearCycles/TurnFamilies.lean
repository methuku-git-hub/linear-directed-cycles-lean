module

public import LinearCycles.TurnTest
public import LinearCycles.RootRestore

/-! A configuration indexes a whole family with a common event. List types, supports, active slots and prices may all vary with the configuration. -/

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

structure Events (P : ∀ i, Law (Ω i)) (Z : Type) where
  value : Z → (∀ i, Ω i) → ℝ
  coords : Z → Finset ι
  localize : ∀ k, Depends (coords k) (value k)
  nonneg : ∀ k y, 0 ≤ value k y
  size : ∀ k, (coords k).card ≤ 6

structure Families (U₀ : Finset (Place p)) (F : ∀ k, Sites.Family (T k) (Place p) V)
    (Y₀ : ∀ k, T k → Finset (Place p)) (N : ℕ) : Prop where
  size : U₀.card ≤ N^2
  inside : ∀ k, (F k).slots ⊆ U₀
  active : ∀ k o, Y₀ k o ⊆ (F k).deep

namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Families U₀ F Y₀ N) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀) (hc : c₀ ≤ exp (1/4))

def collection (s : Stage E p J n F₀ D₂) (h : Families U₀ F Y₀ N) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀) (hc : c₀ ≤ exp (1/4)) :
    Collection E (Place p) (Sigma T) (spacing N) (windowSize p.radius N) c₀ (markFactor N F₀) where
  slots z := guardSlots (F z.1) (Y₀ z.1) z.2
  weights z := W z.1 z.2
  observable z := H.value z.1
  coords z := H.coords z.1
  localize z := H.localize z.1
  nonneg z := H.nonneg z.1
  domain := U₀
  inside z := ((h.active _ _).trans (F z.1).inside).trans (h.inside _)
  windows z := slots_window s.scale _ (fun _ => rfl)
  width := by unfold spacing; omega
  positive := pow_pos s.scale.pos _
  charge := s.scale.charge s.site hc

def groups (s : Stage E p J n F₀ D₂) (h : Families U₀ F Y₀ N) (H : Events P Z)
    (W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀) (hc : c₀ ≤ exp (1/4)) :
    (s.collection h H W hc).Groups Z where
  index := Sigma.fst
  event := H.value
  support := H.coords
  nonneg := H.nonneg
  law _ := rfl
  coords _ := rfl
  size := H.size

variable [Fintype Z]

theorem sum_members (k : Z) (f : Sigma T → ℝ) :
    ∑ z ∈ (s.groups h H W hc).members k, f z = ∑ o, f ⟨k,o⟩ := by
  rw [Collection.Groups.members,Finset.sum_filter,Fintype.sum_sigma]
  simp only [groups]
  rw [sum_eq_single k]
  · simp
  · intro l _ hl
    simp [hl]
  simp

theorem family_subtotal (k : Z) (x : ∀ i, Ω i) (A : Finset (Place p × V)) :
    (s.groups h H W hc).subtotal J j x A k = current E J j F₀ (W k) x A := by
  rw [Collection.Groups.subtotal,s.sum_members,current,Finset.mul_sum]
  rfl

end Stage

end LinearCycles.Guards
end
