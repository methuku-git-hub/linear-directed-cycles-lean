module

public import LinearCycles.PairErasure

/-! At any violation select a nonempty set of positive weight to erase. Site limits come first, so subsequent global erasures can use the strong site bounds. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}

def Cheap (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (Y : I → ℝ) (W : Item Ω → ℝ) :=
  ∀ q, 0 < W q → L.prices S D B Y W q < 1

structure Enforced (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (Γ Y : I → ℝ) (W : Item Ω → ℝ) : Prop where
  sites : L.Sites D W
  roots : L.Roots D Γ W
  distant : Distant S D W
  cheap : L.Cheap S D B Y W

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem positive_entry (he : 0 < ∑ q ∈ E, W q) : ∃ q ∈ E, 0 < W q := by
  by_contra! hn
  exact (not_le_of_gt he) (sum_nonpos hn)

theorem Fixed.step (hf : Fixed B Γ Y ρ₀) (hw : ∀ q, 0 ≤ W q) (hu : L.Adequate S D)
    (hh : ¬ L.Enforced S D B Γ Y W) :
    ∃ E : Finset (Item Ω), (∃ q ∈ E, 0 < W q) ∧
      ∀ i, L.total S D B Γ Y ρ₀ (trim E W) i ≤ L.total S D B Γ Y ρ₀ W i := by
  by_cases hs : L.Sites D W
  · by_cases hr : L.Roots D Γ W
    · by_cases hd : Distant S D W
      · have he : ¬ L.Cheap S D B Y W := fun h => hh ⟨hs,hr,hd,h⟩
        unfold Cheap at he
        push Not at he
        obtain ⟨q,hq,hp⟩ := he
        refine ⟨{q},⟨q,mem_singleton_self _,hq⟩,fun i => hf.erase_direct hw ?_⟩
        intro t ht _ _
        rwa [mem_singleton.mp ht]
      unfold Distant at hd
      push Not at hd
      obtain ⟨v,z,hvz,he⟩ := hd
      exact ⟨_,positive_entry ((exp_pos _).trans he),hf.erase_far hw hs hu hvz he⟩
    unfold Roots at hr
    push Not at hr
    obtain ⟨v,he⟩ := hr
    have hp : 0 < weighted Γ W (pairRows D (v,v)) :=
      (zero_lt_one.trans_le (one_le_pow₀ L.large)).trans he
    obtain ⟨q,hq,hp⟩ := positive_entry hp
    have hq' : 0 < W q := pos_of_mul_pos_right hp (zero_le_one.trans (hf.premium q.1))
    exact ⟨_,⟨q,hq,hq'⟩,hf.erase_root hw hs hu he⟩
  unfold Sites at hs
  push Not at hs
  obtain ⟨i,v,he⟩ := hs
  exact ⟨_,positive_entry ((L.positive _ _).trans he),hf.erase_site hw he S⟩

end Limits

end LinearCycles.ListChoice
end
