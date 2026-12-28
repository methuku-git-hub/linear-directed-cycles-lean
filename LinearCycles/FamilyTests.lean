module

public import LinearCycles.PlainTests
public import LinearCycles.PreparedCores

/-! Construct the tests for one family. Any subset of deep positions can be guarded, allowing removal of a witness window that depends on the list. -/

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

def guardSlots (F : Sites.Family T (Place p) V) (Y : T → Finset (Place p)) (o : T) :
    Slots (Place p) V := ⟨Y o,Prod.fst,F.visit o⟩

def familyTests (E : Experiment P V ρ δ N) (hs : WindowScale p.radius N)
    (hr : ρ ≤ siteLimit N) (hc : c₀ ≤ exp (1/4)) (F₀ : ℕ)
    (hy : ∀ o, Y₀ o ⊆ F.deep) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀) :
    Collection E (Place p) T (spacing N) (windowSize p.radius N) c₀ (markFactor N F₀) where
  slots := guardSlots F Y₀
  weights := W
  observable _ _ := 1
  coords _ := ∅
  localize := fun _ _ _ _ => rfl
  nonneg := fun _ _ => zero_le_one
  domain := F.slots
  inside := fun o => (hy o).trans F.inside
  windows := fun o => slots_window hs _ (fun _ => rfl)
  width := by unfold spacing; omega
  positive := pow_pos hs.pos _
  charge := hs.charge hr hc

variable (E : Experiment P V ρ δ N) (hs : WindowScale p.radius N)
    (hr : ρ ≤ siteLimit N) (hc : c₀ ≤ exp (1/4)) (F₀ : ℕ)
    (hy : ∀ o, Y₀ o ⊆ F.deep) (W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀)

theorem family_risk (hj : Set.InjOn J ↑(range n)) (hd : F.slots.card ≤ N^2)
    (hk : 2*(3*D₂)+241 ≤ F₀)
    (hi : markFactor N F₀ ^ B₀.card * ∑ o, (W o).value B₀ ≤ (N:ℝ)^110) :
    (independent P).prob ((familyTests E hs hr hc F₀ hy W).bad J n D₂ B₀) ≤
      exp (-((N:ℝ)^20)) :=
  (familyTests E hs hr hc F₀ hy W).plain_risk (fun _ _ => rfl) (fun _ => rfl)
    hj hs.large (hr.trans hs.rate) hd hk hi

theorem family_success (hi : ∀ A : Finset (Place p × V), markFactor N F₀ ^ A.card * ∑ o, (W o).value A +
      cutoff N (3*D₂) ≤ (N:ℝ)^110)
    (h : ∀ A, ¬ (familyTests E hs hr hc F₀ hy W).bad J n D₂ A x)
    (hj : j ≤ n) (A : Finset (Place p × V)) :
    |markFactor N F₀^A.card * ∑ o, (W o).adjusted E (past J j) x A -
      markFactor N F₀^A.card * ∑ o, (W o).value A| ≤ cutoff N (3*D₂) :=
  (familyTests E hs hr hc F₀ hy W).plain_success (fun _ _ => rfl) (fun _ => rfl) hi h hj A

def beginPrices (F : Sites.Family T (Place p) V) (Y : T → Finset (Place p)) (N : ℕ)
    {w : T → ℝ} (hw : ∀ o, 0 ≤ w o) (o : T) : Prices (guardSlots F Y o) (spacing N) 1 :=
  Prices.initial _ _ (hw o)

theorem begin_empty (F : Sites.Family T (Place p) V) (Y : T → Finset (Place p)) (N : ℕ)
    {w : T → ℝ} (hw : ∀ o, 0 ≤ w o) (o : T) : (beginPrices F Y N hw o).value ∅ = w o := by
  simp [beginPrices,Prices.initial,Slots.valid,Apart]

end LinearCycles.Guards
end
