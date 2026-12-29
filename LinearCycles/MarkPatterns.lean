module

public import LinearCycles.LiveTerms

/-! Every marked version that contributes uses at most one label at each slot. A list of all possible markings can therefore be bounded without counting arbitrary subsets of the whole label set. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

def shortSets (Y : Finset V) (k : ℕ) := (range (k+1)).biUnion fun i => Y.powersetCard i

theorem mem_shortSets {k : ℕ} (h : Z ⊆ Y) (hk : Z.card ≤ k) : Z ∈ shortSets Y k :=
  mem_biUnion.mpr ⟨Z.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩

theorem shortSets_size {k : ℕ} (h : (Y.card:ℝ) ≤ exp L) (hl : 0 ≤ L) :
    ((shortSets Y k).card:ℝ) ≤ exp ((k:ℝ)*(L+1)) := by
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s := range (k+1)) (t := fun i => Y.powersetCard i))) ?_
  rw [Nat.cast_sum]
  have hs (j : ℕ) (hj : j ∈ range (k+1)) : ((Y.powersetCard j).card:ℝ) ≤ exp L ^ k := by
    rw [card_powersetCard]
    refine le_trans (Nat.cast_le.mpr (Nat.choose_le_pow Y.card j)) ?_
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) h _).trans
      (pow_le_pow_right₀ (one_le_exp_iff.mpr hl) (by have := mem_range.mp hj; omega))
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add,exp_nat_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)

variable {c₀ : ℝ} {E : Experiment P V ρ δ N} {S : Finset ι}
    {A : Finset (I × V)} {J : ℕ → ι} {x y : ∀ i, Ω i}
namespace Collection
variable (F : Collection E I ν D K c₀ M) {z : ν}

omit [DecidableEq ι] in
theorem mark_limit (hz : 0 < (F.weights z).value A) : A.card ≤ F.domain.card := by
  have hh := ((F.weights z).support A hz).1
  have he : Set.InjOn Prod.fst (↑A : Set (I × V)) := by
    intro u hu v hv huv
    exact Prod.ext huv ((hh u hu).2.symm.trans ((congrArg (F.slots z).label huv).trans (hh v hv).2))
  rw [← card_image_of_injOn he]
  exact card_le_card (image_subset_iff.mpr (fun i hi => F.inside z (hh _ hi).1))

variable {F} (h : F.Local S Y)
include h

theorem Local.pattern (hx : (independent P).mass x ≠ 0) (hu : F.finalValue A z x ≠ 0) :
    A ∈ shortSets (F.domain ×ˢ Y) F.domain.card := by
  obtain ⟨hl,hp⟩ := F.live_of_value hx hu
  refine mem_shortSets ?_ (F.mark_limit hp)
  intro i hi
  obtain ⟨ha,he⟩ := ((F.weights z).support A hp).1 i hi
  exact mem_product.mpr ⟨F.inside z ha, he ▸ h.sites z hl _ ha⟩

end Collection

end LinearCycles.Guards
end
