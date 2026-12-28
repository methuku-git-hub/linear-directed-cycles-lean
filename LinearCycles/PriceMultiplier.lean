module

public import LinearCycles.ActualBounds

/-! List multipliers commute with both reservation stages. Thus the exponential test can be evaluated on the actual surviving mass. -/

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
variable {w : T → ℝ}
variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type} [∀ i, Fintype (Ω' i)]
  {P' : ∀ i, Law (Ω' i)} {ρ' δ' : ℝ} {E' : Experiment P' V ρ' δ' N}
  {J' : ℕ → ι'} {n' : ℕ} {x' : ∀ i, Ω' i} {u' : T → ℝ}
variable [Fintype V]
namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)

def gained (F : Sites.Family T (Place p) V) (N D₂ : ℕ) (hw : ∀ o, 0 ≤ w o) :=
  beginPrices F (fun _ => F.deep) N (w := fun o => F.start N D₂ o * w o)
    (fun o => mul_nonneg (F.start_le _ _ o).1 (hw o))

theorem gained_empty (F : Sites.Family T (Place p) V) (N D₂ : ℕ) (hw : ∀ o, 0 ≤ w o) (o : T) :
    (gained F N D₂ hw o).value ∅ = (actualStart F N D₂ o).value ∅ * w o := by
  rw [gained,begin_empty,actual_empty]

omit [Fintype V] in
theorem after_mul {c' : ℝ} {W' : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c'}
    (h : (W' o).value B₀ = (W o).value B₀ * b) (x : ∀ i, Ω i) :
    (s.after W' x o).value B₀ = (s.after W x o).value B₀ * b := by
  simp only [after,deliver,Prices.pass,Prices.adjusted,weight,h]
  ring

theorem gained_final (F : Sites.Family T (Place p) V) (hw : ∀ o, 0 ≤ w o) (x : ∀ i, Ω i)
    (x' : ∀ i, Ω' i) (o : T) :
    (s'.after (s.after (gained F N D₂ hw) x) x' o).value ∅ = s.finalMass s' F x x' o * w o :=
  s'.after_mul (s.after_mul (gained_empty F N D₂ hw o) x) x'

omit [Fintype V] in
theorem after_ready {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (h : Starts F₀ W) (hx : s.passed h.ready x) : Ready F₀ (s.after W x) :=
  s.next_ready h hx (retain_nn _ _ _ _) (retain_le _ _ _ _)

omit [Fintype V] in
theorem marked_upper {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) 1}
    (h : Starts F₀ W) (hx : s.passed h.ready x) (hx' : s'.passed (s.after_ready h hx) x')
    (A : Finset (Place p × V)) :
    scaled F₀ (s'.after (s.after W x) x') A ≤ (N:ℝ)^110 := by
  have hh := s.final_le s' h hx (retain_nn E F D₂ x) (retain_le _ _ _ _) hx'
    (retain_nn E' F D₂ x') (retain_le _ _ _ _) A
  refine hh.trans ?_
  have he : cutoff N (3*D₂) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.one)
  linarith only [h.value A,he,s.slack]

end Stage

end LinearCycles.Guards
end
