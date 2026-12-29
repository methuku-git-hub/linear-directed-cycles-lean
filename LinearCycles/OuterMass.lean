module

public import LinearCycles.OuterTotal

/-! For total mass count roots on a list instead of in a ball around an output coordinate. At an ordinary insertion only a bounded segment of the list contributes. -/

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
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
variable (ho : S.Ordered) (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q) (hl : l ≤ S.height)
    (hf : S.Fading D B W a) (hs : ∀ q, S.Separated D a l q (Q q))
    (hg : S.Growth D A)

structure Enclosed (R : Retained V) (a : V × V) (E : Finset V) : Prop where
  sites : R.sites ⊆ E
  roots : ∀ j ∈ outward R a, j.1.1 ∈ E

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem interval_enclosed (S : Scheme V) (D : Lists I V Ω) (ι : Key V) (q : Item Ω) :
    Enclosed (S.interval D ι q) ι.1 (S.inside D q ι.1.1 ι.2) := by
  constructor
  · intro z hz
    obtain ⟨he,ht⟩ := mem_filter.mp (mem_sdiff.mp hz).1
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,ht⟩
  intro j hj
  obtain ⟨hj,hh⟩ := mem_filter.mp hj
  obtain ⟨he,_,ht⟩ := interval_key hj
  rw [arrival,ite_eq_right hh] at ht
  exact mem_filter.mpr ⟨(key_keep.mp he).1.1.2.2.1,ht⟩

theorem last_enclosed (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :
    Enclosed (S.distant D a q) a (D.foot q) :=
  ⟨fun _ hz => ((last_separated S D a q).sites _ hz).1,
    fun _ hj => (key_full.mp (distant_full (mem_filter.mp hj).1)).1.2.2.1⟩

theorem Separated.layer_mass (hs : S.Separated D a l q R) (hg : S.Growth D A)
    (he : Enclosed R a E) (hc : 0 ≤ C) (hk : 1 ≤ k)
    (hh : ∀ j ∈ outward R a, c₁ j ≤ C) :
    ∑ j ∈ outerAt R a k, c₁ j ≤ E.card * (A*k*C) := by
  rw [by_root (E := E) (fun j hj hn => False.elim (hn (he.roots _ (mem_filter.mp hj).1)))]
  refine le_trans (b := ∑ _z ∈ E, A*k*C) (sum_le_sum fun z _ => ?_) ?_
  · have ht : (∑ j ∈ outerRoot R a k z, c₁ j) ≤ ∑ _j ∈ outerRoot R a k z, C :=
      sum_le_sum fun j hj => hh _ (mem_filter.mp (mem_filter.mp hj).1).1
    rw [sum_const,nsmul_eq_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (hs.outer_count hg hk z) hc)
  rw [sum_const,nsmul_eq_mul]

theorem Separated.outer_mass (hs : S.Separated D a l q R) (hg : S.Growth D A)
    (he : Enclosed R a E) (hc : 0 ≤ C) (hu : (E.card:ℝ) ≤ u)
    (hh : ∀ j ∈ outward R a, c₁ j ≤ C) :
    ((R.sites.card:ℝ) + ∑ j ∈ outward R a, c₁ j) ≤ u * (1+A*(l:ℝ)^2*C) := by
  have ht : 0 < A := by linarith only [hg.large]
  have hm : (∑ j ∈ outward R a, c₁ j) ≤ ∑ _k ∈ Icc 1 l, u * (A*l*C) := by
    rw [hs.outer_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    refine (hs.layer_mass hg he hc hk hh).trans ?_
    exact mul_le_mul hu
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk') ht.le) hc)
      (by positivity) ((Nat.cast_nonneg _).trans hu)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hm
  exact (add_le_add ((Nat.cast_le.mpr (card_le_card he.sites)).trans hu) hm).trans_eq (by ring)

end Scheme

end LinearCycles.ListChoice
end
