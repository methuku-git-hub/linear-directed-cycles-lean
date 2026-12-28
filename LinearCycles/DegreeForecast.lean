module

public import LinearCycles.SeedTraffic

/-! Given any past and any replacement at one coordinate, count the observed arc choices and charge the remaining arcs at their original rates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {S : Finset (Coordinate V)} {x : Draw X A} {i : Coordinate V} {d : ℝ}

def taken (x : Draw X A) (b : Arc V) : ℝ :=
  if ∃ j, color X j b (choices x b) then 1 else 0

omit [Fintype V] [Fintype A] in
theorem taken_limits (x : Draw X A) (b : Arc V) : 0 ≤ taken x b ∧ taken x b ≤ 1 := by
  unfold taken
  split <;> norm_num

theorem mean_taken (S : Finset (Coordinate V)) (x : Draw X A) (b : Arc V) :
    (reveal (sample P a) S x).mean (fun y => taken y b) =
      if .inl b ∈ S then taken x b else 2*p * ∑ u, J b u := by
  have h := coordinate_mean (freeze (sample P a) S x) (.inl b)
    (fun y : Choice X => if ∃ j, color X j b y then (1:ℝ) else 0)
  refine h.trans ?_
  rw [freeze]
  split
  · exact Law.mean_point (choices x b) (fun y => if ∃ j, color X j b y then (1:ℝ) else 0)
  have h' := active_mean X a b (fun _ _ => 1)
  simp only [Law.mean_const,mul_one] at h'
  exact h'

theorem next_taken (S : Finset (Coordinate V)) (x : Draw X A) (i : Coordinate V)
    (t : Outcome X A i) (b : Arc V) :
    (reveal (sample P a) S (Function.update x i t)).mean (fun y => taken y b) ≤
      taken x b + (if Sum.inl b = i then 1 else 0) + 2*p * ∑ u, J b u := by
  have hp := a.rate
  have hn := (taken_limits x b).1
  have hm : 0 ≤ ∑ u, J b u := sum_nonneg fun _ _ => a.nn _ _
  rw [mean_taken]
  split
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    split
    · exact (taken_limits _ _).2.trans (le_add_of_nonneg_left hn)
    next h =>
      simp [taken,choices,Function.update_of_ne h]
  exact le_add_of_nonneg_left (by split <;> linarith)

def sparse (Z : Finset V) (d : ℝ) (x : Draw X A) : Prop :=
  ∀ v, (∑ k ∈ Z, taken x (v,k)) ≤ 5*d ∧ (∑ k ∈ Z, taken x (k,v)) ≤ 5*d

theorem update_degree {b : V → Arc V} (hb : Function.Injective b)
    (hx : (∑ k ∈ Z, taken x (b k)) ≤ 5*d) (hJ : (∑ k ∈ Z, ∑ u, J (b k) u) ≤ 2*m)
    (S : Finset (Coordinate V)) (i : Coordinate V) (t : Outcome X A i) :
    (reveal (sample P a) S (Function.update x i t)).mean
      (fun y => ∑ k ∈ Z, taken y (b k)) ≤ 5*d+1+4*(p*m) := by
  rw [Law.sum]
  refine (sum_le_sum (fun k _ => next_taken P a S x i t (b k))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have hi : (∑ k ∈ Z, if Sum.inl (b k) = i then (1:ℝ) else 0) ≤ 1 := by
    rw [← sum_image (show Function.Injective (fun k => (Sum.inl (b k) : Coordinate V))
      from Sum.inl_injective.comp hb).injOn (f := fun j => if j = i then (1:ℝ) else 0)]
    rw [sum_ite_eq']
    split <;> norm_num
  have hp := a.rate
  linarith only [hi,hx,mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 2*p)]

end LinearCycles.Sampling
end
