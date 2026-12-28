module

public import LinearCycles.EndTerms

/-! The zero-mark end test pays the whole deletion cost. Multiple coordinates hitting the same list can only increase the test. -/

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
variable {c₀ : ℝ} {Q : Slots I V} {E : Experiment P V ρ δ N}

def Experiment.survival (E : Experiment P V ρ δ N) (Y : Finset V) (x : ∀ i, Ω i) : ℝ :=
  if ∃ i, E.hit Y i (x i) then 0 else 1

omit [DecidableEq ι] in
theorem Experiment.survival_unit (E : Experiment P V ρ δ N) (Y : Finset V) (x : ∀ i, Ω i) :
    0 ≤ E.survival Y x ∧ E.survival Y x ≤ 1 := by
  unfold survival
  split <;> norm_num

omit [DecidableEq ι] in
theorem Experiment.survived (hh : 0 < E.survival Y x) (i : ι) : ¬E.hit Y i (x i) := by
  intro hi
  simp only [survival,ite_eq_left (show ∃ j, E.hit Y j (x j) from ⟨i,hi⟩)] at hh
  exact lt_irrefl _ hh

namespace Collection
variable (F : Collection E I ν D K c₀ M) (S : ν → Finset V)

omit [DecidableEq ι] in
theorem survival_loss (x : ∀ i, Ω i) (z : ν) :
    1 - E.survival (S z) x ≤ ∑ i, (F.endTerms S).observable (z,i) x := by
  have hp (i) (_ : i ∈ univ) : 0 ≤ (F.endTerms S).observable (z,i) x := (F.endTerms S).nonneg _ _
  unfold Experiment.survival
  split
  next he =>
    obtain ⟨i,hi⟩ := he
    refine le_trans ?_ (single_le_sum hp (mem_univ i))
    simp [endTerms,hi]
  rw [sub_self]
  exact sum_nonneg hp

variable [Fintype ν]

theorem payment (hn : past J n = univ) (x : ∀ i, Ω i) :
    ∑ z, (1-E.survival (S z) x) * (F.weights z).adjusted E univ x ∅ ≤
      ((F.endTerms S).tests ∅).total J n x := by
  rw [Tests.total,Fintype.sum_prod_type]
  refine sum_le_sum fun z _ => ?_
  simp only [(F.endTerms S).actual hn,card_empty,pow_zero,one_mul]
  change (1 - E.survival (S z) x) * (F.weights z).adjusted E univ x ∅ ≤
    ∑ i, (F.weights z).adjusted E univ x ∅ * (F.endTerms S).observable (z,i) x
  rw [← Finset.mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_left (F.survival_loss S x z) ((F.weights z).adjusted_nn _ _ _ _)

end Collection

end LinearCycles.Guards
end
