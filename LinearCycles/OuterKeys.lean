module

public import LinearCycles.CentralSum

/-! Different-root terms and hit sites satisfy a common distance condition. It applies also to the last insertion where the lower cutoff is the horizon index. -/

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

def remote (S : Scheme V) (a : V × V) (l k : ℕ) (z : V) :=
  (S.radius a:ℝ) < S.metric.dist a.1 z ∧ (l:ℝ) < S.metric.dist a.1 z ∧
    S.width * (k:ℝ) < S.metric.dist a.1 z

structure Separated (S : Scheme V) (D : Lists I V Ω) (a : V × V) (l : ℕ)
    (q : Item Ω) (R : Retained V) : Prop where
  sites : ∀ z ∈ R.sites, z ∈ D.foot q ∧ S.remote a l 0 z
  keys : ∀ j ∈ outward R a, j ∈ (S.full D q).keys ∧ j.2 ≤ l ∧ S.remote a l j.2 j.1.1

def outerAt (R : Retained V) (a : V × V) (k : ℕ) :=
  (outward R a).filter fun j => j.2 = k

def outerRoot (R : Retained V) (a : V × V) (k : ℕ) (z : V) :=
  (outerAt R a k).filter fun j => j.1.1 = z

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem remote_site (hz : z ∈ (S.keep D a q).sites) (hl : (l:ℝ) < S.metric.dist a.1 z) :
    z ∈ D.foot q ∧ S.remote a l 0 z := by
  obtain ⟨hz,hh⟩ := mem_filter.mp hz
  exact ⟨hz,hh,hl,by simp only [Nat.cast_zero,mul_zero]; exact (Nat.cast_nonneg _).trans_lt hl⟩

theorem Ordered.separated (ho : S.Ordered) (hi : S.keyed ι) (D : Lists I V Ω) (q : Item Ω) :
    S.Separated D ι.1 (previous ι.2) q (S.interval D ι q) := by
  constructor
  · intro z hz
    obtain ⟨hm,he⟩ := mem_sdiff.mp hz
    have hh := (mem_filter.mp hm).1
    exact remote_site hh (lt_of_not_ge fun hl => he (mem_filter.mpr ⟨hh,hl⟩))
  intro j hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  obtain ⟨hm,hl,hu⟩ := interval_key hj
  rw [arrival,ite_eq_right hn] at hl hu
  obtain ⟨hr,hw⟩ := max_lt_iff.mp (other_root hm hn)
  refine ⟨keep_keys hm,ho.consecutive _ (mem_filter.mp hi.2).1 _
    (mem_filter.mp (key_keep.mp hm).1.2).1 ?_,hr,hl,hw⟩
  have ht : 1 ≤ (S.width:ℝ) := by exact_mod_cast (show 1 ≤ S.width by have := ho.wide; omega)
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) j.2) ht).trans_lt
    (hw.trans_le hu)

theorem last_separated (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :
    S.Separated D a S.height q (S.distant D a q) := by
  constructor
  · intro z hz
    obtain ⟨hm,he⟩ := mem_sdiff.mp hz
    exact remote_site hm (lt_of_not_ge fun hl => he (mem_filter.mpr ⟨hm,hl⟩))
  intro j hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  obtain ⟨hm,he⟩ := mem_sdiff.mp hj
  obtain ⟨hr,hw⟩ := max_lt_iff.mp (other_root hm hn)
  refine ⟨keep_keys hm,S.below _ (mem_filter.mp (key_keep.mp hm).1.2).1,hr,?_,hw⟩
  exact lt_of_not_ge fun hl => he (mem_filter.mpr ⟨hm,by rwa [arrival,ite_eq_right hn]⟩)

theorem Separated.outer_sum (hs : S.Separated D a l q R) (f : Key V → ℝ) :
    ∑ j ∈ outward R a, f j = ∑ k ∈ Icc 1 l, ∑ j ∈ outerAt R a k, f j := by
  refine (sum_fiberwise_of_maps_to (s := outward R a) (t := Icc 1 l)
    (g := fun j => j.2) (fun j hj => ?_) f).symm
  have hh := hs.keys j hj
  have ht := level_pos (mem_filter.mp (key_full.mp hh.1).2).1
  exact mem_Icc.mpr ⟨by omega,hh.2.1⟩

theorem Separated.outer_root (hs : S.Separated D a l q R) (hj : β ∈ outerAt R a k) :
    β.1.1 ∈ D.foot q ∧ S.remote a l k β.1.1 ∧ β.1.2 ∈ S.inside D q β.1.1 k := by
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  obtain ⟨hm,_,hr⟩ := hs.keys β hj
  obtain ⟨hb,hh⟩ := key_full.mp hm
  subst k
  exact ⟨hb.2.2.1,hr,second_inside (mem_filter.mpr ⟨mem_tests.mpr hb,hh⟩)⟩

theorem Separated.outer_count (hs : S.Separated D a l q R) (hg : S.Growth D A)
    (hk : 1 ≤ k) (z : V) : ((outerRoot R a k z).card:ℝ) ≤ A*k := by
  refine le_trans ?_ (hg.bound q z k (by exact_mod_cast hk))
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun j => j.1.2) ?_ ?_)
  · intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    rw [← hz]
    exact (hs.outer_root hj).2.2
  intro j hj i hi he
  obtain ⟨hj,hz⟩ := mem_filter.mp hj
  obtain ⟨hi,hy⟩ := mem_filter.mp hi
  have he₂ := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  exact Sigma.ext (Prod.ext (hz.trans hy.symm) he) (heq_of_eq he₂)

end Scheme

end LinearCycles.ListChoice
end
