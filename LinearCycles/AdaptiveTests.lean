module

public import LinearCycles.LocalEstimates
public import LinearCycles.CommonFuture

/-! Tests may be chosen after seeing coordinates disjoint from those they test. The error bound is uniform over supported choices and does not pay for their number. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable {S T R : Finset ι} {H : ℝ} {x : ∀ i, Ω i}

theorem disjoint_reads (hx : (independent P).mass x ≠ 0) {Q : (∀ i, Ω i) → Prop}
    (h : ReadsOn P S Q) (hd : Disjoint T S) :
    (reveal P T x).prob Q = (independent P).prob Q := by
  let f := fun y => if Q (project P y) then (1:ℝ) else 0
  have hf : Depends S f := by
    intro y z e
    simp only [f,h _ _ (project_mass P y) (project_mass P z) (project_agree P e)]
  refine Eq.trans ?_ ((disjoint_mean P T x hf hd).trans (project_prob P Q))
  apply Law.congr
  intro y hy
  simp only [f,project_fixed P (supported_reveal P hx hy)]

theorem mean_bound_support {A : Type} [Fintype A] (p : Law A) {f : A → ℝ}
    (h : ∀ x, p.mass x ≠ 0 → f x ≤ H) : p.mean f ≤ H := by
  refine le_trans ?_ (p.mean_const H).le
  apply sum_le_sum
  intro x _
  by_cases hx : p.mass x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) (p.nonneg x)

theorem Reliable.adaptive (Q : (∀ i, Ω i) → (∀ i, Ω i) → Prop)
    (h : ∀ x, (independent P).mass x ≠ 0 → Reliable P S H (Q x))
    (he : ∀ x y, (independent P).mass x ≠ 0 → (independent P).mass y ≠ 0 →
      Agree T x y → (Q x y ↔ Q y y)) (hd : Disjoint T S)
    (hs : S ⊆ R) (ht : T ⊆ R) : Reliable P R H (fun x => Q x x) := by
  constructor
  · intro x y hx hy e
    exact ((h x hx).reads _ _ hx hy (fun i hi => e i (hs hi))).trans
      (he x y hx hy (fun i hi => e i (ht hi)))
  unfold prob
  rw [← total_mean P T]
  apply mean_bound_support
  intro x hx
  have hq : ReadsOn P S (fun y => ¬Q x y) :=
    fun _ _ hy hz e => not_congr ((h x hx).reads _ _ hy hz e)
  refine le_trans ?_ (Eq.trans_le (disjoint_reads P hx hq hd) (h x hx).risk)
  refine le_of_eq (Law.congr _ ?_)
  intro y hy
  by_cases hq' : Q y y <;> simp [he x y hx (supported_reveal P hx hy) (reveal_support P T x y hy),hq']

end LinearCycles.Law
end
