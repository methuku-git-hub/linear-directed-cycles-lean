module

public import LinearCycles.FeedbackRule

/-! Telescope the successive unnormalized numerators. If no level exceeds the radius then the stage at the horizon is still the initial value. -/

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
variable {G' : Key V → Proposals Ω → ℝ} {r' : Key V → ℝ}

def through (S : Scheme V) (a : V × V) (h : ℕ) := (S.steps a).filter (· ≤ h)

def tailChange (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) (r : Key V → ℝ)
    (x : Proposals Ω) :=
  (S.keep D a q).numerator D q r x - (S.stage D a q S.height).numerator D q r x

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem through_empty (hh : h ≤ S.radius a) : S.through a h = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
  obtain ⟨he,hl⟩ := mem_filter.mp hl
  exact not_lt.mpr (hl.trans hh) (mem_filter.mp he).2

theorem Ordered.through_step (ho : S.Ordered) (hh : h ∈ S.steps a) :
    S.through a h = insert h (S.through a (previous h)) := by
  have hk := (mem_filter.mp hh).1
  ext l
  simp only [through,mem_filter,mem_insert]
  constructor
  · rintro ⟨hl,he⟩
    exact he.eq_or_lt.imp_right (fun hn =>
      ⟨hl,ho.consecutive h hk l (mem_filter.mp hl).1 hn⟩)
  rintro (rfl|⟨hl,he⟩)
  · exact ⟨hh,le_rfl⟩
  exact ⟨hl,he.trans (ho.lower _ hk).le⟩

theorem Ordered.stage_sum (ho : S.Ordered) (ha : S.valid a) (D : Lists I V Ω)
    (q : Item Ω) (r : Key V → ℝ) (x : Proposals Ω) (h : ℕ) (hh : h ∈ S.levels) :
    (∑ l ∈ S.through a h, S.added D ⟨a,l⟩ q r x) =
      (S.stage D a q h).numerator D q r x - 1 := by
  have hempty (k : ℕ) (hk : k ≤ S.radius a) :
      (∑ l ∈ S.through a k, S.added D ⟨a,l⟩ q r x) =
        (S.stage D a q k).numerator D q r x - 1 := by
    rw [through_empty hk,stage_empty hk,sum_empty]
    simp [Retained.numerator,Retained.hit,Capped.raw,Capped.empty]
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hk : h ≤ S.radius a
    · exact hempty h hk
    have hl := ho.lower h hh
    have hi : h ∉ S.through a (previous h) := fun he => not_le.mpr hl (mem_filter.mp he).2
    have he : (∑ l ∈ S.through a (previous h), S.added D ⟨a,l⟩ q r x) =
        (S.stage D a q (previous h)).numerator D q r x - 1 := by
      by_cases hm : previous h ≤ S.radius a
      · exact hempty _ hm
      exact ih _ hl (ho.closed h hh ((radius_bounds ha).1.trans_lt (lt_of_not_ge hm)))
    rw [ho.through_step (mem_filter.mpr ⟨hh,lt_of_not_ge hk⟩),sum_insert hi,he]
    exact sub_add_sub_cancel _ _ _

theorem Ordered.telescope (ho : S.Ordered) (ha : S.valid a) (D : Lists I V Ω)
    (q : Item Ω) (r : Key V → ℝ) (x : Proposals Ω) :
    (∑ l ∈ S.steps a, S.added D ⟨a,l⟩ q r x) + S.tailChange D a q r x =
      (S.keep D a q).numerator D q r x - 1 := by
  have he := ho.stage_sum ha D q r x _ ho.top
  have hh : S.through a S.height = S.steps a :=
    filter_true_of_mem fun l hl => S.below l (mem_filter.mp hl).1
  rw [hh] at he
  rw [he,tailChange,add_comm,sub_add_sub_cancel]

end Scheme

end LinearCycles.ListChoice
end
