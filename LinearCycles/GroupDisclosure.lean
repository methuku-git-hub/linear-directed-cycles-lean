module

public import LinearCycles.AffectedTerms

/-! Observables shared by many lists, such as the sampled configuration of one turn. Grouping by configuration avoids charging the number of possible lists. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Filter
variable {J : ℕ → ι} {x : ∀ i, Ω i} {c₀ : ℝ} {A : Finset (I × V)}
variable {E : Experiment P V ρ δ N} {Z : Type} {z : ν} {F₀ D₂ J₀ r : ℕ}

namespace Collection
variable (F : Collection E I ν D K c₀ M)

theorem ordinary_update (hd : δ ≤ 1/10) (hi : (F.coords z).card ≤ 6)
    (hj : J j ∉ past J j) (A : Finset (I × V)) (x : ∀ i, Ω i) (a : Ω (J j)) :
    (F.tests A).term J z (j+1) (Function.update x (J j) a) ≤
      M^A.card * (F.weights z).adjusted E (past J j) x A *
      (4 * (reveal P (past J (j+1)) (Function.update x (J j) a)).mean (F.observable z)) := by
  refine (F.ordinary hd hi A J (j+1) (Function.update x (J j) a)).trans ?_
  rw [past_succ,Prices.adjusted,weight_insert _ _ _ _ _ _ hj]
  have hp := mul_nonneg (pow_nonneg F.positive.le A.card) ((F.weights z).adjusted_nn E (past J j) x A)
  have he := mul_le_mul_of_nonneg_left (factor_two (E := E)
    ((F.slots z).sites D A) (J j) a) hp
  have hm := (reveal P (insert (J j) (past J j)) (Function.update x (J j) a)).ge_zero (F.nonneg z)
  unfold Prices.adjusted at *
  linarith only [mul_le_mul_of_nonneg_right he hm]

structure Groups (F : Collection E I ν D K c₀ M) (Z : Type) where
  index : ν → Z
  event : Z → (∀ i, Ω i) → ℝ
  support : Z → Finset ι
  nonneg : ∀ k y, 0 ≤ event k y
  law : ∀ z, F.observable z = event (index z)
  coords : ∀ z, F.coords z = support (index z)
  size : ∀ k, (support k).card ≤ 6

namespace Groups
variable {F} [Fintype ν] [Fintype Z] (G : Groups F Z)

def members (k : Z) := univ.filter fun z => G.index z = k
def usingAt (i : ι) := univ.filter fun k => i ∈ G.support k

def subtotal (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) (A : Finset (I × V)) (k : Z) :=
  ∑ z ∈ G.members k, M^A.card * (F.weights z).adjusted E (past J j) x A

include G
omit [Fintype ν] [Fintype Z] [DecidableEq ι] in
theorem six (z : ν) : (F.coords z).card ≤ 6 := by
  rw [G.coords]
  exact G.size _

theorem regroup (i : ι) (f : ν → ℝ) :
    ∑ z ∈ F.affected i, f z = ∑ k ∈ G.usingAt i, ∑ z ∈ G.members k, f z := by
  have hm : ∀ z ∈ F.affected i, G.index z ∈ G.usingAt i := by
    intro z hz
    simpa only [affected,usingAt,mem_filter,G.coords] using
      (show G.index z ∈ univ ∧ i ∈ F.coords z from ⟨mem_univ _,(mem_filter.mp hz).2⟩)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun k hk => ?_
  have he : i ∈ G.support k := (mem_filter.mp hk).2
  have hh : (F.affected i).filter (fun z => G.index z = k) = G.members k := by
    ext z
    simp only [affected,members,mem_filter,G.coords,mem_univ,true_and]
    exact and_iff_right_of_imp fun h => by rw [h]; exact he
  rw [hh]

end Groups
end Collection

end LinearCycles.Guards
end
