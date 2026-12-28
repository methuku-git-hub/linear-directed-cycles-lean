module

public import LinearCycles.GuardSuccess

/-! A positive surviving weight comes from a positive input and avoids every reservation on tested sites. With the end deletion this applies to every bulk visit. -/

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

omit [DecidableEq ι] in
theorem Prices.positive {Q : Slots I V} {W : Prices Q D c₀} {A : Finset (I × V)}
    (hh : 0 < W.adjusted E univ x A) :
    0 < W.value A ∧ ∀ i, ¬E.hit (Q.sites D A) i (x i) := by
  constructor
  · by_contra! he
    have hu := le_antisymm he (W.nonneg A)
    simp [adjusted,weight,hu] at hh
  intro i hi
  have hz : ∏ j, Law.factor P (E.hit (Q.sites D A)) j (x j) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [Law.factor,hi])
  rw [adjusted,weight,hz,mul_zero] at hh
  exact lt_irrefl _ hh

namespace Stage
variable (s : Stage E p J n F₀ D₂)

theorem before_positive (hh : 0 < (s.after W x o).value B₀) :
    0 < (W o).value B₀ ∧ (∀ i, ¬ E.hit (F.endBulk N D₂ o) i (x i)) ∧
    ∀ i, ¬ E.hit ((guardSlots F Y₀ o).sites (spacing N) B₀) i (x i) := by
  change 0 < retain E F D₂ x o * (W o).adjusted E univ x B₀ at hh
  have hp := Prices.positive (pos_of_mul_pos_right hh (retain_nn _ _ _ _ _))
  exact ⟨hp.1,Experiment.survived (pos_of_mul_pos_left hh ((W o).adjusted_nn _ _ _ _)),hp.2⟩

theorem avoids {W : ∀ o, Prices (guardSlots F (fun _ => F.deep) o) (spacing N) c₀}
    (hh : 0 < (s.after W x o).value ∅) {a : Place p} (ha : a ∈ F.slots)
    (hv : F.bulk N D₂ (F.visit o a)) (i : ι) : F.visit o a ∉ E.reserve i (x i) := by
  intro hu
  obtain ⟨_,he,hb⟩ := s.before_positive hh
  by_cases hd : a ∈ F.deep
  · refine hb i ⟨_,mem_image.mpr ⟨a,?_,rfl⟩,hu⟩
    exact mem_filter.mpr ⟨hd,by simp⟩
  exact he i ⟨_,Sites.Family.mem_endBulk.mpr ⟨⟨a,ha,hd,rfl⟩,hv⟩,hu⟩

end Stage

end LinearCycles.Guards
end
