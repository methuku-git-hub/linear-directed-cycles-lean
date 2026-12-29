module

public import LinearCycles.RootDecay

/-! At the same root, only the current index can enter. Group those keys by the ceiling of the distance to the second site. -/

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

def central (R : Retained V) (a : V × V) := R.keys.filter fun j => j.1.1 = a.1

def outward (R : Retained V) (a : V × V) := R.keys.filter fun j => j.1.1 ≠ a.1

def shell (S : Scheme V) (j : Key V) := ⌈S.gap j.1⌉₊

structure CenteredAt (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (a : V × V)
    (h : ℕ) (Y : Finset (Key V)) : Prop where
  root : ∀ j ∈ Y, j.1.1 = a.1
  second : ∀ j ∈ Y, j.1.2 ∈ D.foot q
  index : ∀ j ∈ Y, j.2 = h
  far : ∀ j ∈ Y, (S.radius a:ℝ) < S.gap j.1

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem interval_key (hj : β ∈ (S.interval D ι q).keys) :
    β ∈ (S.keep D ι.1 q).keys ∧
      (previous ι.2:ℝ) < S.arrival ι.1 β ∧ S.arrival ι.1 β ≤ ι.2 := by
  obtain ⟨he,hg⟩ := mem_sdiff.mp hj
  obtain ⟨hk,hl⟩ := mem_filter.mp he
  exact ⟨hk,lt_of_not_ge (fun h => hg (mem_filter.mpr ⟨hk,h⟩)),hl⟩

theorem Ordered.central_at (ho : S.Ordered) (hi : S.keyed ι) (D : Lists I V Ω) (q : Item Ω) :
    S.CenteredAt D q ι.1 ι.2 (central (S.interval D ι q) ι.1) := by
  refine ⟨fun _ hj => (mem_filter.mp hj).2,?_,?_,?_⟩
  · exact fun _ hj => (key_full.mp (interval_earlier ho (mem_filter.mp hj).1).1).1.2.2.2
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    obtain ⟨hk,hl,hu⟩ := interval_key hj
    rw [arrival,ite_eq_left he] at hl hu
    have hh : j.2 ≤ ι.2 := by exact_mod_cast hu
    refine hh.eq_or_lt.resolve_right (fun ht => ?_)
    have h' := ho.consecutive ι.2 (mem_filter.mp hi.2).1 j.2
      (mem_filter.mp (key_keep.mp hk).1.2).1 ht
    exact hl.not_ge (by exact_mod_cast h')
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have hn := (key_keep.mp (interval_key hj).1).2
  rwa [omitAt,ite_eq_left he,not_le] at hn

theorem distant_central (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) :
    central (S.distant D a q) a = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
  obtain ⟨hd,he⟩ := mem_filter.mp hj
  obtain ⟨hk,hn⟩ := mem_sdiff.mp hd
  refine hn (mem_filter.mpr ⟨hk,?_⟩)
  rw [arrival,ite_eq_left he]
  exact_mod_cast S.below j.2 (mem_filter.mp (key_keep.mp hk).1.2).1

theorem CenteredAt.later (hy : S.CenteredAt D q a h Y₁) (hj : β ∈ Y₁) :
    S.radius a < S.shell β := by
  exact Nat.cast_lt (α := ℝ) |>.mp ((hy.far _ hj).trans_le (Nat.le_ceil _))

theorem CenteredAt.radius (hy : S.CenteredAt D q a h Y₁) (hj : β ∈ Y₁) :
    (S.radius β.1:ℝ) = 8 * (S.shell β:ℝ) := by
  have hh := hy.far _ hj
  have ht : β.1.1 ≠ β.1.2 := by
    intro he
    rw [gap,he,S.metric.self] at hh
    exact not_lt_of_ge (Nat.cast_nonneg _) hh
  rw [Scheme.radius,ite_eq_right ht,shell]
  push_cast
  rfl

theorem CenteredAt.count (hy : S.CenteredAt D q a h Y₁) (hg : S.Growth D A)
    (hn : 1 ≤ n₀) :
    ((Y₁.filter fun j => S.shell j = n₀).card:ℝ) ≤ A*n₀ := by
  refine le_trans ?_ (hg.bound q a.1 n₀ (by exact_mod_cast hn))
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun j => j.1.2) ?_ ?_)
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hy.second j hj,?_⟩
    rw [← hy.root j hj,← he]
    exact Nat.le_ceil _
  intro j hj k hk he
  have hj' := (mem_filter.mp hj).1
  have hk' := (mem_filter.mp hk).1
  have he₁ := (hy.root _ hj').trans (hy.root _ hk').symm
  have he₂ := (hy.index _ hj').trans (hy.index _ hk').symm
  exact Sigma.ext (Prod.ext he₁ he) (heq_of_eq he₂)

end Scheme

end LinearCycles.ListChoice
end
