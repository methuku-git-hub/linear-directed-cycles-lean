module

public import LinearCycles.LastSlot

/-! Cost of a suffix hitting a set of vertices after a specified prefix.
The set may depend on that prefix. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Kernel
variable {X : Digraph V} {e : V} {Y : List A → V}
variable {D} (hy : D.LastSlot X e Y) (hf : D.Framed X e) (ht : VertexTransitive X) (hn : 0 < n)

omit [Fintype V] in
theorem slot_nonneg (D : Model A V) (ht : VertexTransitive X) (e : V)
    (Y : List A → V) (n : ℕ) (u v : V) :
    0 ≤ D.slotRow ht e Y n u v := by
  apply avg_nonneg
  intro x _
  unfold atEnd
  split
  · exact (weight_mem D.test_unit _).1
  exact le_rfl

include hy ht hn

omit [Fintype V] in
theorem LastSlot.hit (x : List A) (S : Finset V) :
    avg D.law n (fun z => if Y (x++z) ∈ S then weight D.test z else 0) =
    ∑ v ∈ S, D.slotRow ht e Y n (D.last x) v := by
  obtain ⟨g,hg,he⟩ := hy.move x
  have hu (v) : D.slotRow ht e Y n (D.last x) v =
      avg D.law n (fun z => if Y (x++z) = v then weight D.test z else 0) := by
    rw [← hg]
    have hv := hy.move_row hn ht g (g⁻¹ • v)
    rw [smul_inv_smul] at hv
    refine hv.trans (avg_congr _ fun z hz => ?_)
    rw [atEnd,he z (by omega),eq_inv_smul_iff]
  simp_rw [hu]
  rw [← avg_sum D.law n S (fun v z => if Y (x++z) = v then weight D.test z else 0)]
  apply avg_congr
  intro z _
  simp

include hf

theorem LastSlot.response (x : List A) (S : Finset V) {b : ℝ} (hs : (S.card:ℝ) ≤ b) :
    ∃ W : V → ℝ, (∀ i, 0 ≤ W i) ∧ ∑ i, W i ≤ b * D.sigma n ∧
      ∀ y : List A, avg D.law n (fun z =>
        if Y (x++y++z) ∈ S then weight D.test z else 0) ≤ W (D.last y) := by
  obtain ⟨g,_,hg⟩ := hf.move x
  refine ⟨fun u => ∑ v ∈ S, D.slotRow ht e Y n (g • u) v,fun _ =>
    sum_nonneg fun _ _ => D.slot_nonneg _ _ _ _ _ _,?_,?_⟩
  · rw [sum_comm]
    have he (v) : ∑ u, D.slotRow ht e Y n (g • u) v = D.sigma n :=
      (Fintype.sum_equiv g.val _ (fun u => D.slotRow ht e Y n u v)
        (fun _ => rfl)).trans (hy.col hn ht v)
    simp_rw [he]
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (total_nonneg _ D.test_unit _)
  intro y
  rw [hy.hit ht hn,hg]

end LinearCycles.Intervals.Model
end
