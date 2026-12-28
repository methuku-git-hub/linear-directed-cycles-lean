module

public import LinearCycles.RootWindow
public import LinearCycles.PriceMultiplier

/-! Removing the witness window decreases the list of tested sites. Pay for this comparison at the end of each experiment using just the omitted slots. -/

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

theorem no_marks (F : Sites.Family T (Place p) V) (Y : T → Finset (Place p)) (o : T) (D : ℕ) :
    (guardSlots F Y o).sites D ∅ = (Y o).image (F.visit o) := by
  simp [Slots.sites,Slots.tested,guardSlots]

namespace Stage
variable (s : Stage E p J n F₀ D₂)

include s
theorem witness_charge (F : Sites.Family T (Place p) V) (v : V) (o : T) (x : ∀ i, Ω i)
    (hb : 0 ≤ b) :
    weight P (E.hit (F.deep.image (F.visit o))) b univ x ≤
      exp (2*(windowSize p.radius N:ℝ)*ρ) *
        weight P (E.hit ((rooted F v N o).image (F.visit o))) b univ x := by
  refine E.window (X := (omitted F v N o).image (F.visit o)) ?_
    (card_image_le.trans (omitted_size s.scale _ _ _)) (image_subset_image (rooted_sub _ _ _ _))
    hb univ x
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact (root_window F v N o a ha).imp (mem_image_of_mem _) (mem_image_of_mem _)

theorem witness_pass {c' : ℝ}
    {W : ∀ o, Prices (guardSlots F (fun _ => F.deep) o) (spacing N) c₀}
    {W' : ∀ o, Prices (guardSlots F (rooted F v N) o) (spacing N) c'}
    (hf : 0 ≤ b) (h : (W o).value ∅ * b ≤ L * (W' o).value ∅) (x : ∀ i, Ω i) :
    (s.after W x o).value ∅ * b ≤
      L * exp (2*(windowSize p.radius N:ℝ)*ρ) * (s.after W' x o).value ∅ := by
  have hh := s.witness_charge F v o x (mul_nonneg ((W o).nonneg ∅) hf)
  have hu := prod_nonneg (s := (univ : Finset ι)) fun i _ =>
    factor_nonneg P (E.hit ((rooted F v N o).image (F.visit o))) i (x i)
  have he := mul_le_mul_of_nonneg_right h hu
  simp only [after,deliver,Prices.pass,Prices.adjusted,no_marks]
  have hr := retain_nn E F D₂ x o
  unfold weight at *
  linarith only [mul_le_mul_of_nonneg_left hh hr, mul_le_mul_of_nonneg_left he
    (mul_nonneg hr (exp_pos (2*(windowSize p.radius N:ℝ)*ρ)).le)]

end Stage

end LinearCycles.Guards
end
