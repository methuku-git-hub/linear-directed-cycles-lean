module

public import LinearCycles.ComparisonScale

/-! Group tangent weights by family. A positive group must have its center within the listing distance of the root. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}

def subtotal (U : Finset (Item Ω)) (W : Item Ω → ℝ) (i : I) :=
  ∑ q ∈ U with q.1 = i, W q

def familyWeight (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ) (a : V × V) :=
  subtotal (S.rows D a) (S.tangent D B W a)

omit [∀ i, Fintype (Ω i)] in
theorem weighted_total (U : Finset (Item Ω)) (W : Item Ω → ℝ) (w : I → ℝ) :
    ∑ i, w i * subtotal U W i = ∑ q ∈ U, w q.1 * W q := by
  simp only [subtotal,sum_filter,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single_of_mem q.1 (mem_univ _)]
  · simp
  exact fun i _ h => by simp [Ne.symm h]

theorem family_total (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (a : V × V) : ∑ i, S.familyWeight D B W a i = S.share D B W a := by
  rw [← tangent_total]
  simpa only [familyWeight,mass,one_mul] using weighted_total (S.rows D a) (S.tangent D B W a) (fun _ => 1)

theorem family_nn (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q) (S : Scheme V) (D : Lists I V Ω)
    (a : V × V) (i : I) : 0 ≤ S.familyWeight D B W a i :=
  sum_nonneg fun q _ => tangent_nn hB hW S D a q

theorem family_live (hw : S.familyWeight D B W a i ≠ 0) :
    D.strong i a.1 ∧ ∃ x, a.1 ∈ D.sites i x := by
  obtain ⟨q,hq,_⟩ := exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  obtain ⟨_,hs,hv,_⟩ := mem_rows.mp hm
  subst i
  exact ⟨hs,q.2,hv⟩

theorem family_scope [Fintype V] (hl : L.Located D N) (hw : S.familyWeight D B W a i ≠ 0) :
    DirectedCycles.ReachWithin (undirected L.graph) (46*L.radius) a.1 (L.center i) := by
  obtain ⟨_,x,hx⟩ := family_live hw
  exact (reverse_underlying (hl.sites i x a.1 hx)).mono (by omega)

theorem subtotal_site (D : Lists I V Ω) (s : State I V Ω) (S : Scheme V) (a : V × V) (i : I) :
    subtotal (S.rows D a) s.item i ≤ D.site s i a.1 := by
  let f := fun x : Ω i => (⟨i,x⟩ : Item Ω)
  have hi : Function.Injective f := fun x y h => by simpa [f] using h
  have hh : ((S.rows D a).filter fun q => q.1 = i) ⊆
      (univ.filter fun x => a.1 ∈ D.sites i x).image f := by
    rintro ⟨j,x⟩ hx
    obtain ⟨hm,rfl⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_rows.mp hm).2.2.1⟩,rfl⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hh (fun q _ _ => s.nonneg _ _)) ?_
  rw [sum_image hi.injOn]
  exact le_rfl

end Scheme

end LinearCycles.ListChoice
end
