module

public import DirectedCycles.FiniteNormalProducts

/-! Short generators for a subgroup of bounded index. -/

public section
open DirectedCycles
open scoped Pointwise
namespace LinearCycles

/-- Schreier generators can be taken in the ball of radius twice the
index plus one. No normality of the subgroup is needed. -/
theorem shortGenerators {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    (S : Set G) (h1 : 1 ∈ S) (hi : S⁻¹ = S) (hg : Subgroup.closure S = ⊤)
    (I : ℕ) (hind : N.index ≤ I) :
    Subgroup.closure (N.subtype ⁻¹' (S ^ (2*I+1))) = ⊤ := by
  let K := Subgroup.closure (N.subtype ⁻¹' (S ^ (2*I+1)))
  let L := K.map N.subtype
  have small : ∀ z ∈ N, z ∈ S ^ (2*I+1) → z ∈ L := by
    intro z hz hw
    exact ⟨⟨z, hz⟩, Subgroup.subset_closure hw, rfl⟩
  have hinv : ∀ z ∈ S ^ I, z⁻¹ ∈ S ^ I := by
    intro z hz
    have h := Set.inv_mem_inv.mpr hz
    rwa [← inv_pow, hi] at h
  have aux : ∀ n : ℕ, ∀ x ∈ S ^ n, ∀ y ∈ S ^ I, y⁻¹ * x ∈ N → y⁻¹ * x ∈ L := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy hm
      have he : x = 1 := hx
      apply small _ hm
      rw [he, mul_one]
      exact Set.pow_subset_pow_right h1 (by omega : I ≤ 2*I+1) (hinv y hy)
    | succ n ih =>
      rw [pow_succ']
      rintro _ ⟨s, hs, x, hx, rfl⟩ y hy hm
      obtain ⟨z, hz, he⟩ := finite_short_coset_representatives S h1 hg N (Quotient.mk'' x)
      have hz' : z ∈ S ^ I := Set.pow_subset_pow_right h1 (by omega : N.index-1 ≤ I) hz
      have hzN : z⁻¹ * x ∈ N := QuotientGroup.eq.mp he
      have hm' : y⁻¹ * s * z ∈ N := by
        have hh := N.mul_mem hm (N.inv_mem hzN)
        simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hh
      have hs' : y⁻¹ * s * z ∈ S ^ (2*I+1) := by
        rw [show 2*I+1 = I+1+I by omega, pow_add, pow_succ]
        exact Set.mul_mem_mul (Set.mul_mem_mul (hinv y hy) hs) hz'
      simpa only [mul_assoc, mul_inv_cancel_left] using L.mul_mem (small _ hm' hs') (ih x hx z hz' hzN)
  apply top_le_iff.mp
  intro x _
  obtain ⟨n, hn⟩ := exists_mem_set_pow S hg x.val
  have hh : x.val ∈ L := by
    simpa only [inv_one, one_mul] using aux n x.val hn 1 (Set.one_mem_pow h1)
      (by simpa only [inv_one, one_mul] using x.property)
  obtain ⟨y, hy, he⟩ := hh
  have he' : y = x := Subtype.ext he
  exact he' ▸ hy

end LinearCycles
