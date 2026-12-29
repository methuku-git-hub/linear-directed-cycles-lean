module

public import LinearCycles.IntoSet
public import LinearCycles.Disclosure

/-! Prescribed positions in independent permutations. The exponent counts each position once. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour.Mix
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}
open Law Tests

variable {I : Type} [Fintype I] [DecidableEq I]

def slice (Z : Finset (I × E)) (i : I) := (Z.filter fun z => z.1 = i).image Prod.snd

omit [Fintype E] in
theorem sum_slice (Z : Finset (I × E)) : ∑ i, (slice Z i).card = Z.card := by
  have h := sum_fiberwise_of_maps_to (s := Z) (t := univ) (g := Prod.fst)
    (fun z _ => mem_univ z.1) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  refine card_image_of_injOn ?_
  intro z hz w hw he
  exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he

def draw (I E : Type) [Fintype I] [DecidableEq I] [Fintype E] : Law (I → Perm E) :=
  independent (fun _ : I => flat (Perm E))

def hits (S : Finset E) (Z : Finset (I × E)) (π : I → Perm E) : Prop :=
  ∀ z ∈ Z, π z.1 z.2 ∈ S

theorem independent_hits (S : Finset E) (Z : Finset (I × E)) :
    (draw I E).prob (hits S Z) = ∏ i, (flat (Perm E)).prob (lands S (slice Z i)) := by
  let f := fun (i : I) (σ : Perm E) =>
    if lands S (slice Z i) σ then (flat (Perm E)).mass σ else 0
  simp_rw [prob_sum]
  rw [Fintype.prod_sum f]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : hits S Z π
  · rw [ite_eq_left h]
    change (∏ i, (flat (Perm E)).mass (π i)) = _
    refine prod_congr rfl fun i _ => (ite_eq_left ?_).symm
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,rfl⟩ := mem_filter.mp hz
    exact h z ha
  rw [ite_eq_right h]
  unfold hits at h
  push Not at h
  obtain ⟨z,hz,hn⟩ := h
  refine (prod_eq_zero (mem_univ z.1) (ite_eq_right ?_)).symm
  exact fun ht => hn (ht z.2 (mem_image_of_mem _ (mem_filter.mpr ⟨hz,rfl⟩)))

theorem hits_bound [Nonempty E] (S : Finset E) (Z : Finset (I × E)) :
    (draw I E).prob (hits S Z) ≤ (S.card / (Fintype.card E : ℝ)) ^ Z.card := by
  rw [independent_hits,← sum_slice Z,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => (prob_range _ _).1) (fun _ _ => one_bound _ _)

end LinearCycles.Tour.Mix
end
