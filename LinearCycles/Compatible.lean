module

public import LinearCycles.Forbidden
public import LinearCycles.Routing

/-! A matching avoiding all conflicts under local sparsity assumptions.
The bound is independent of the total number of centers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]

variable {V : Type} (src dst : E → V)

def cells := (univ : Finset (Cell E)).filter fun a => src a.2 = dst a.1

variable (S : Finset (Cell E)) (R : Cell E → Cell E → Prop)

def edges := (S ×ˢ S).filter fun b => R b.1 b.2

omit [Fintype E] in
theorem edge_count (hs : ∀ a b, R a b → R b a)
    (M k : ℕ) (hm : ∀ p, (singles S p).card ≤ M)
    (hk : ∀ a ∈ S, (S.filter (R a)).card ≤ k) (p : Cell E) :
    (doubles (edges S R) p).card ≤ 2 * M * k := by
  let F := fun a => (S.filter (R a)).image fun b => (a,b)
  let U := (singles S p).biUnion F
  have hU : U.card ≤ M * k := by
    apply le_trans card_biUnion_le
    refine le_trans (b := ∑ _a ∈ singles S p, k) ?_ ?_
    · exact sum_le_sum fun a ha => card_image_le.trans (hk a (mem_filter.mp ha).1)
    simpa using Nat.mul_le_mul_right k (hm p)
  have hu (a b : Cell E) (ha : a ∈ S) (hb : b ∈ S) (hr : R a b) (ht : touches p a) :
      (a,b) ∈ U := mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,ht⟩,
    mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hr⟩,rfl⟩⟩
  have ht : doubles (edges S R) p ⊆ U ∪ U.image Prod.swap := by
    rintro ⟨a,b⟩ h
    obtain ⟨he,hd⟩ := mem_filter.mp h
    obtain ⟨he,hr⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp he
    rcases hd with h|h
    · exact mem_union_left _ (hu a b ha hb hr h)
    exact mem_union_right _ (mem_image.mpr ⟨(b,a),hu b a hb ha (hs _ _ hr) h,rfl⟩)
  have hc := (card_le_card ht).trans (card_union_le _ _)
  have hi : (U.image Prod.swap).card ≤ U.card := card_image_le
  rw [mul_assoc,two_mul]
  omega

theorem compatible (π : Perm E) (hπ : ∀ i, src (π i) = dst i)
    (hs : ∀ a b, R a b → R b a) (hr : ∀ a, ¬ R a a)
    (t M k : ℕ) (ht : 4 ≤ t) (hd : ∀ j, t+1 ≤ (exits src (src j)).card)
    (ha : ∀ p, 16 * (singles (cells src dst \ S) p).card ≤ t)
    (hm : ∀ p, (singles S p).card ≤ M)
    (hk : ∀ a ∈ S, (S.filter (R a)).card ≤ k) (hb : 32*M*k ≤ t^2) :
    ∃ σ : Perm E, (∀ i, src (σ i) = dst i) ∧ (∀ i, (i,σ i) ∈ S) ∧
      ∀ i j, ¬R (i,σ i) (j,σ j) := by
  have he (b) (h : b ∈ edges S R) : b.1 ≠ b.2 := by
    have hf := (mem_filter.mp h).2
    intro h'
    rw [h'] at hf
    exact hr _ hf
  have hq (p) : 16 * (doubles (edges S R) p).card ≤ t^2 := by
    refine le_trans (Nat.mul_le_mul_left _ (edge_count S R hs M k hm hk p)) ?_
    rw [← mul_assoc,← mul_assoc]
    exact hb
  obtain ⟨σ,hσ,hA,hB⟩ := avoid_pairs _ _ src dst π hπ t ht hd he ha hq
  have hi (i) : (i,σ i) ∈ S := by
    by_contra hn
    exact hA i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hσ i⟩,hn⟩)
  exact ⟨σ,hσ,hi,fun i j h => hB i j (mem_filter.mpr
    ⟨mem_product.mpr ⟨hi i,hi j⟩,h⟩)⟩

end LinearCycles.Tour
end
