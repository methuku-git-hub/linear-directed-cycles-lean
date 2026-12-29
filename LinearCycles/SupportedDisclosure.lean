module

public import LinearCycles.SupportChoice
public import LinearCycles.Histories

/-! A conditional expectation on supported histories depends only on the coordinates needed by its integrand on the support. This includes controls involving a single possible next outcome. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable {x y : ∀ i, Ω i} {i : ι} {S : Finset ι} {a : Ω i}

def DependsOn (S : Finset ι) (f : (∀ i, Ω i) → ℝ) :=
  ∀ x y, (independent P).mass x ≠ 0 → (independent P).mass y ≠ 0 →
    Agree S x y → f x = f y

theorem supported_update (hx : (independent P).mass x ≠ 0) (ha : (P i).mass a ≠ 0) :
    (independent P).mass (Function.update x i a) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro k hk
  by_cases e : k = i
  · subst k
    rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact fun h => hx (prod_eq_zero hk h)

omit [Fintype ι] [∀ i, Fintype (Ω i)] in
theorem agree_update (he : Agree S x y) (i : ι) (a : Ω i) :
    Agree S (Function.update x i a) (Function.update y i a) := by
  intro k hk
  by_cases e : k = i
  · subst k; simp
  rw [Function.update_of_ne e,Function.update_of_ne e,he k hk]

theorem supported_reveal (hx : (independent P).mass x ≠ 0) (hy : (reveal P S x).mass y ≠ 0) :
    (independent P).mass y ≠ 0 := by
  have hh := balance P S x y
  exact left_ne_zero_of_mul (hh ▸ mul_ne_zero hx hy : (independent P).mass y * (reveal P S y).mass x ≠ 0)

theorem local_reveal {f : (∀ i, Ω i) → ℝ} (hf : DependsOn P S f) (hn : ∀ z, 0 ≤ f z)
    (T : Finset ι) : DependsOn P S (fun x => (reveal P T x).mean f) := by
  let g := fun x => f (project P x)
  have hg : Depends S g := fun x y he =>
    hf _ _ (project_mass P x) (project_mass P y) (project_agree P he)
  have hh (x : ∀ i, Ω i) (hx : (independent P).mass x ≠ 0) :
      (reveal P T x).mean f = (reveal P T x).mean g := by
    apply Law.congr
    intro z hz
    rw [show g z = f (project P z) from rfl,project_fixed P (supported_reveal P hx hz)]
  intro x y hx hy he
  dsimp only
  rw [hh x hx,hh y hy]
  exact reveal_congr P T x y hg (fun _ => hn _) (fun i hi => he i (mem_inter.mp hi).1)

end LinearCycles.Law
end
