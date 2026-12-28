module

public import LinearCycles.Active

/-! The surviving colors supply the cut criterion for exact balancing
and force connectivity of every completion. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
open Allocation
variable {W : Kernel V} {B p τ : ℝ} {R : Bool → Finset (Arc V)}
  (s : Sampled Z W B p R)
include s

omit [Fintype V] in
theorem cross_card (U : Finset V) :
    (univ.filter fun e : Active R => start e ∈ U ∧ finish e ∉ U ∧ must e).card =
      countIn (R false) (cut Z W (Z ∩ U) true) := by
  rw [cut_inter]
  simpa only [cut,out,iff_true,not_true_eq_false,iff_false,and_assoc] using
    must_count s (out U true)

omit [Fintype V] in
theorem balance_input : Tour.CutCondition (start (R := R)) finish must := by
  intro U
  have hi : (univ.filter fun e : Active R => finish e ∈ U ∧ start e ∉ U ∧ must e).card =
      countIn (R false) (cut Z W (Z ∩ U) false) := by
    rw [cut_inter]
    simpa [cut,out,and_assoc,and_comm,and_left_comm] using must_count s (out U false)
  have ho : (univ.filter fun e : Active R => start e ∈ U ∧ finish e ∉ U).card =
      countIn (R false) (cut Z W (Z ∩ U) true) + countIn (R true) (cut Z W (Z ∩ U) true) := by
    rw [cut_inter]
    simpa [cut,out] using active_count s (out U true)
  rw [hi,ho]
  have he := s.cut_count (Z ∩ U) inter_subset_left
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add]
  have h₀ := Nat.cast_nonneg (α := ℝ) (countIn (R false) (cut Z W (Z ∩ U) false))
  linarith [(he false false).2,(he true false).1,(he true true).1]

theorem mandatory_cross (net : Network X r τ B Z W) (hb : 0 < B) (hp : 0 < p) :
    Tour.MandatoryCross (start (R := R)) finish must := by
  rintro U ⟨i,hi⟩ ⟨j,hj⟩
  have hs : (Z ∩ U).Nonempty := ⟨start i,mem_inter.mpr ⟨active_start s _,hi⟩⟩
  have ht : (Z \ (Z ∩ U)).Nonempty :=
    ⟨start j,mem_sdiff.mpr ⟨active_start s _,fun h => hj (mem_inter.mp h).2⟩⟩
  have hu := net.cuts (Z ∩ U) inter_subset_left hs ht
  have h₀ : 0 < cost (Z ∩ U) Z W := by linarith
  have he := (s.cut_count (Z ∩ U) inter_subset_left true false).1
  have hy : 0 < (countIn (R false) (cut Z W (Z ∩ U) true) : ℝ) :=
    lt_of_lt_of_le (by positivity) he
  rw [← cross_card s U] at hy
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hy)
  exact ⟨a,(mem_filter.mp ha).2⟩

omit [Fintype V] in
theorem total_mandatory :
    9/10 * (p*B) * (Z.card : ℝ) ≤ (R false).card := by
  have he : (∑ v ∈ Z, ((univ.filter fun e : Active R => start e = v ∧ must e).card : ℝ))
      = (R false).card := by
    let Y := univ.filter (must (R := R))
    have hh := sum_fiberwise_of_maps_to (s := Y) (t := Z)
      (g := start) (fun i _ => active_start s i) (fun _ => (1:ℝ))
    rw [← mandatory_card R]
    simpa [Y,filter_filter,and_comm] using hh
  rw [← he,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun v hv => (enough s hv).1

theorem many_mandatory (net : Network X r τ B Z W)
    (hτ : τ ≤ 1/10^6) (hp : 0 < p) (hb : 0 < B) :
    p * Nat.card V / 2 ≤ (R false).card := by
  have h₁ : (1-2*τ)*Nat.card V ≤ (Z.card:ℝ)*((1+4*τ)*B) := by
    apply net.total.1.trans
    simpa using sum_le_sum (s := Z) (fun i _ => (net.degrees i).2)
  have hh : 0 ≤ p*B*(Z.card:ℝ) := by positivity
  have hn := mul_le_mul_of_nonneg_right hτ (show 0 ≤ p * (Nat.card V : ℝ) by positivity)
  have hx := mul_le_mul_of_nonneg_right hτ hh
  linarith [total_mandatory s,mul_le_mul_of_nonneg_left h₁ hp.le,
    show 0 ≤ p*(Nat.card V : ℝ) by positivity]

end LinearCycles.Tests
end
