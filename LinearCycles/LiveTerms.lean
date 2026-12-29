module

public import LinearCycles.SupportedDisclosure
public import LinearCycles.MarkedTransport

/-! The support of a collection uses only terms with a positive price for some marking and a nonzero observable on a possible draw. This allows a collection to include zero terms at arbitrarily distant places. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {c₀ : ℝ} {E : Experiment P V ρ δ N} {S : Finset ι}
    {A : Finset (I × V)} {J : ℕ → ι} {x y : ∀ i, Ω i}
namespace Collection
variable (F : Collection E I ν D K c₀ M) {z : ν}

def live (z : ν) :=
  (∃ B, 0 < (F.weights z).value B) ∧
  ∃ x, (independent P).mass x ≠ 0 ∧ F.observable z x ≠ 0

structure Local (S : Finset ι) (Y : Finset V) : Prop where
  sites : ∀ z, F.live z → ∀ i ∈ (F.slots z).active, (F.slots z).label i ∈ Y
  outcomes : ∀ z, F.live z → DependsOn P S (F.observable z)
  hits : ∀ x, (independent P).mass x ≠ 0 → ∀ i, ∀ v ∈ Y, v ∈ E.reserve i (x i) → i ∈ S

def finalValue (A : Finset (I × V)) (z : ν) (x : ∀ i, Ω i) :=
  weight P ((F.tests A).H z) ((F.tests A).w z) univ x * F.observable z x

theorem live_of_value (hx : (independent P).mass x ≠ 0) (h : F.finalValue A z x ≠ 0) :
    F.live z ∧ 0 < (F.weights z).value A := by
  have hm : (F.weights z).value A ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hp := lt_of_le_of_ne ((F.weights z).nonneg A) (Ne.symm hm)
  exact ⟨⟨⟨A,hp⟩,x,hx,right_ne_zero_of_mul h⟩,hp⟩

variable {F} (h : F.Local S Y)
include h

theorem Local.depends (A : Finset (I × V)) (z : ν) : DependsOn P S (F.finalValue A z) := by
  intro x y hx hy he
  by_cases hz : F.live z
  · unfold finalValue weight
    rw [h.outcomes z hz x y hx hy he]
    refine congrArg (· * F.observable z y) (congrArg (_ * ·) (prod_congr rfl fun i _ => ?_))
    by_cases hi : i ∈ S
    · rw [he i hi]
    have hv (u : ∀ i, Ω i) (hu : (independent P).mass u ≠ 0) : ¬ (F.tests A).H z i (u i) := by
      rintro ⟨v,hv,hr⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact hi (h.hits _ hu _ _ (h.sites z hz a (mem_filter.mp ha).1) hr)
    simp only [factor,ite_eq_right (hv x hx),ite_eq_right (hv y hy)]
  have hv (u : ∀ i, Ω i) (hu : (independent P).mass u ≠ 0) : F.finalValue A z u = 0 := by
    by_contra hn
    exact hz (F.live_of_value hu hn).1
  rw [hv x hx,hv y hy]

theorem Local.term (A : Finset (I × V)) (J : ℕ → ι) (z : ν) (j : ℕ) :
    DependsOn P S ((F.tests A).term J z j) :=
  local_reveal P (h.depends A z) (fun y => mul_nonneg
    (weight_nonneg P _ _ _ y ((F.tests A).positive z)) (F.nonneg z y)) _

end Collection

end LinearCycles.Guards
end
