module

public import LinearCycles.SiteControl
public import LinearCycles.EndSites

/-! Start the guard experiment with the unnormalized mass after the preliminary exclusions. Record the bounds needed at the empty marking. -/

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
variable [Fintype V]

def actualStart (F : Sites.Family T (Place p) V) (N D₂ : ℕ) :=
  beginPrices F (fun _ => F.deep) N (w := F.start N D₂) (fun o => (F.start_le _ _ o).1)

theorem actual_empty (F : Sites.Family T (Place p) V) (N D₂ : ℕ) (o : T) :
    (actualStart F N D₂ o).value ∅ = F.start N D₂ o :=
  begin_empty _ _ _ _ _

theorem actual_sum (F : Sites.Family T (Place p) V) (N D₂ F₀ : ℕ) :
    scaled F₀ (actualStart F N D₂) ∅ = ∑ o, F.start N D₂ o := by
  simp only [scaled,card_empty,pow_zero,one_mul,actual_empty]

theorem actual_one (F : Sites.Family T (Place p) V) (N D₂ F₀ : ℕ) :
    scaled F₀ (actualStart F N D₂) ∅ ≤ 1 := by
  rw [actual_sum]
  exact (sum_le_sum (fun o _ => (F.start_le N D₂ o).2)).trans_eq F.law.norm

def visits (F : Sites.Family T (Place p) V) (v : V) (o : T) :=
  ∃ a ∈ F.slots, F.visit o a = v

theorem actual_visit (F : Sites.Family T (Place p) V) (N D₂ F₀ : ℕ) (v : V) :
    scaled F₀ (Guards.restrict (actualStart F N D₂) (visits F v)) ∅ ≤ F.site v := by
  simp only [scaled,card_empty,pow_zero,one_mul,Guards.restrict,Prices.onlyIf,actual_empty]
  unfold Sites.Family.site Law.mean
  refine sum_le_sum fun o _ => ?_
  by_cases hh : visits F v o
  · have hv : throughSite F.slots (F.visit o) v = 1 := ite_eq_left hh
    simp only [ite_eq_left hh,hv,mul_one]
    exact (F.start_le _ _ _).2
  rw [ite_eq_right hh]
  exact mul_nonneg (F.law.nonneg _) (throughSite_unit _ _ _).1

theorem Stage.initial_ends (s : Stage E p J n F₀ D₂) (h : Starts F₀ (actualStart F N D₂)) :
    SiteBound F₀ D₂ (actualStart F N D₂) (fun v o => v ∈ F.endBulk N D₂ o) 0 := by
  refine h.site s.one (by have := s.size; omega) (fun v => ?_)
  simp only [scaled,card_empty,pow_zero,one_mul,Guards.restrict,Prices.onlyIf,actual_empty]
  exact F.end_mass N D₂ v

end LinearCycles.Guards
end
