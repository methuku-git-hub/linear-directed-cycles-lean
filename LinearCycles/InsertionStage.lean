module

public import LinearCycles.PreviousLevel

/-! The partial numerator at a distance cutoff uses only corrections of smaller rank, including at the same root and level. -/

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

def arrival (S : Scheme V) (a : V × V) (j : Key V) :=
  if j.1.1 = a.1 then (j.2:ℝ) else S.metric.dist a.1 j.1.1

def stage (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) (h : ℕ) : Retained V :=
  ⟨(S.keep D a q).sites.filter fun v => S.metric.dist a.1 v ≤ h,
    (S.keep D a q).keys.filter fun j => S.arrival a j ≤ h⟩

def Includes (R U : Retained V) := U.sites ⊆ R.sites ∧ U.keys ⊆ R.keys

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem stage_mono (hl : l ≤ h) :
    Includes (S.stage D a q h) (S.stage D a q l) := by
  have ht : (l:ℝ) ≤ h := by exact_mod_cast hl
  exact ⟨fun _ hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,le_trans (mem_filter.mp hj).2 ht⟩,
    fun _ hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,le_trans (mem_filter.mp hj).2 ht⟩⟩

theorem keep_stage (S : Scheme V) (D : Lists I V Ω) (a : V × V) (q : Item Ω) (h : ℕ) :
    Includes (S.keep D a q) (S.stage D a q h) := ⟨filter_subset _ _,filter_subset _ _⟩

theorem other_root (hj : ι ∈ (S.keep D a q).keys) (he : ι.1.1 ≠ a.1) :
    max (S.radius a:ℝ) (S.width * (ι.2:ℝ)) < S.metric.dist a.1 ι.1.1 := by
  have ho := (key_keep.mp hj).2
  rwa [omitAt,ite_eq_right he,not_le] at ho

theorem same_root (hj : ι ∈ (S.keep D a q).keys) (he : ι.1.1 = a.1) :
    8 * S.radius a < S.radius ι.1 := by
  obtain ⟨⟨⟨hv,_⟩,_⟩,ho⟩ := key_keep.mp hj
  rw [omitAt,ite_eq_left he,not_le] at ho
  refine Nat.cast_lt (α := ℝ) |>.mp ?_
  push_cast
  linarith only [ho,(radius_bounds hv).2]

theorem arrival_late (hj : ι ∈ (S.keep D a q).keys) : (S.radius a:ℝ) < S.arrival a ι := by
  rw [arrival]
  split
  next he =>
    have hh := (mem_filter.mp (key_keep.mp hj).1.2).2
    have hl := same_root hj he
    exact_mod_cast (show S.radius a < ι.2 by omega)
  next he => exact (le_max_left _ _).trans_lt (other_root hj he)

theorem stage_empty (hl : h ≤ S.radius a) :
    S.stage D a q h = ⟨∅,∅⟩ := by
  have ht : (h:ℝ) ≤ S.radius a := by exact_mod_cast hl
  unfold stage
  congr 1
  · refine eq_empty_iff_forall_notMem.mpr fun _ hv => ?_
    obtain ⟨hi,hv⟩ := mem_filter.mp hv
    exact not_lt.mpr (hv.trans ht) (mem_filter.mp hi).2
  refine eq_empty_iff_forall_notMem.mpr fun _ hj => ?_
  obtain ⟨hi,hj⟩ := mem_filter.mp hj
  exact not_lt.mpr (hj.trans ht) (arrival_late hi)

theorem Ordered.earlier (ho : S.Ordered) (hj : ι ∈ (S.stage D a q h).keys) :
    S.rank ι < S.rank ⟨a,h⟩ := by
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  rw [arrival] at ht
  split at ht
  next he =>
    have hl : ι.2 ≤ h := by exact_mod_cast ht
    rcases hl.eq_or_lt with hl|hl
    · have hh := (mem_filter.mp (key_keep.mp hj).1.2).2
      refine wider hl hh ?_
      have hw := same_root hj he
      change S.radius a < S.radius ι.1
      omega
    exact S.smaller hl
  next he =>
    refine S.smaller ?_
    change ι.2 < h
    have hw : 1 ≤ (S.width:ℝ) := by exact_mod_cast (show 1 ≤ S.width by have := ho.wide; omega)
    have hl := (le_max_right _ _).trans_lt (other_root hj he)
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) ι.2) hw).trans_lt
      (hl.trans_le ht)

end Scheme

end LinearCycles.ListChoice
end
