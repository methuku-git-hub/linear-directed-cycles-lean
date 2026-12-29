module

public import LinearCycles.ListGrowth

/-! Sum a nonuniform charge on the omitted keys. The final coefficient is independent of the number of levels, of the horizon and of the density. -/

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
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
variable {e : Key V → ℝ}

def countFactor (S : Scheme V) (A : ℝ) := A^2*(1+S.width)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem countFactor_nn (S : Scheme V) (A : ℝ) : 0 ≤ S.countFactor A := by
  unfold countFactor
  positivity

theorem level_sum (S : Scheme V) : ∑ h ∈ S.levels, ((h:ℝ)^2)⁻¹ ≤ 1 := by
  rw [← sum_attach S.levels (fun h => ((h:ℝ)^2)⁻¹)]
  have hu := Kernel.length_loss (len := fun i : ↥S.levels => i.val)
    (w := fun i : ↥S.levels => ((i.val:ℝ)^2)⁻¹)
    Subtype.val_injective (m := 1) le_rfl (fun i => level_pos i.property) (fun i => by simp)
  simpa using hu

theorem erased_sum (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) (e : Key V → ℝ) :
    (∑ β ∈ (S.full D q).keys \ (S.keep D a q).keys, e β) =
      ∑ h ∈ S.levels, ∑ b ∈ S.erasedAt D a q h, e ⟨b,h⟩ := by
  rw [removed_keys,Finset.sum_sigma]
  simp only [erasedAt,sum_filter]
  rw [sum_comm (s := S.levels)]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ?_]
  exact (filter_subset _ _).trans (filter_subset _ _)

theorem erased_mem (hb : b ∈ S.erasedAt D a q h) :
    (⟨b,h⟩ : Key V) ∈ (S.full D q).keys := by
  obtain ⟨hv,hh⟩ := mem_filter.mp (S.erased_level D a q h hb)
  exact key_full.mpr ⟨mem_tests.mp hv,hh⟩

theorem Growth.level_charge (hg : S.Growth D A) (ha : S.valid a)
    (hh : h ∈ S.levels) (hc : 0 ≤ C)
    (he : ∀ j ∈ (S.full D q).keys, e j ≤ C / (j.2:ℝ)^4) :
    (∑ b ∈ S.erasedAt D a q h, e ⟨b,h⟩) ≤
      S.countFactor A * S.radius a * C * ((h:ℝ)^2)⁻¹ := by
  refine le_trans (b := ∑ _b ∈ S.erasedAt D a q h, C / (h:ℝ)^4)
    (sum_le_sum fun _ hb => he _ (erased_mem hb)) ?_
  rw [sum_const,nsmul_eq_mul]
  have hp : 0 < (h:ℝ) := zero_lt_one.trans_le (level_one hh)
  refine (mul_le_mul_of_nonneg_right (hg.erased ha hh q) (by positivity : 0 ≤ C/(h:ℝ)^4)).trans_eq ?_
  unfold countFactor
  field_simp

theorem Growth.total_charge (hg : S.Growth D A) (ha : S.valid a)
    (hc : 0 ≤ C) (he : ∀ j ∈ (S.full D q).keys, e j ≤ C / (j.2:ℝ)^4) :
    (∑ j ∈ (S.full D q).keys \ (S.keep D a q).keys, e j) ≤
      S.countFactor A * S.radius a * C := by
  rw [erased_sum]
  refine (sum_le_sum (fun _ hh => hg.level_charge ha hh hc he)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (S.countFactor_nn A)
    (Nat.cast_nonneg _)) hc) S.level_sum

end Scheme

end LinearCycles.ListChoice
end
