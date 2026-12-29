module

public import LinearCycles.InfluenceSupport

/-! The correction at a key depends only on labeled visits to its ball. The conditional means are fixed before this round. -/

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
variable {x' : Proposals Ω}

def sameVisits (S : Scheme V) (D : Lists I V Ω) (j : Key V) (x y : Proposals Ω) :=
  ∀ v, S.withinKey j v → ∀ i, v ∈ D.offered i (x i) ↔ v ∈ D.offered i (y i)

section
omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem Ordered.same_inside (ho : S.Ordered) (hx : S.sameVisits D ι x x')
    (hj : β ∈ (S.stage D ι.1 q ι.2).keys) : S.sameVisits D β x x' :=
  fun _ hv => hx _ (ho.fits hj hv)

theorem stage_hit (hx : S.sameVisits D ι x x') (hs : R.sites ⊆ (S.stage D ι.1 q ι.2).sites) :
    R.hit D q x ↔ R.hit D q x' := by
  unfold Retained.hit
  refine exists_congr fun v => and_congr_right fun hv => ?_
  unfold struck
  exact and_congr_right fun _ => exists_congr fun i =>
    and_congr (hx v (stage_site (hs hv)) i) Iff.rfl

theorem stage_numerator (hx : S.sameVisits D ι x x')
    (hh : Includes (S.stage D ι.1 q ι.2) R)
    (hr : ∀ j ∈ (S.stage D ι.1 q ι.2).keys, F x j = F x' j) :
    R.numerator D q (F x) x = R.numerator D q (F x') x' := by
  rw [numerator_eq (r' := F x') (fun _ h => hr _ (hh.2 h))]
  unfold Retained.numerator
  rw [stage_hit hx hh.1]

theorem Ordered.same_added (ho : S.Ordered) (hi : S.keyed ι) (hx : S.sameVisits D ι x x')
    (hr : ∀ j ∈ (S.stage D ι.1 q ι.2).keys, F x j = F x' j) :
    S.added D ι q (F x) x = S.added D ι q (F x') x' :=
  congrArg₂ (· - ·) (stage_numerator hx ⟨Subset.rfl,Subset.rfl⟩ hr)
    (stage_numerator hx (stage_mono (ho.lower _ (mem_filter.mp hi.2).1).le) hr)

end

theorem Ordered.local_values (ho : S.Ordered) (hi : S.keyed ι) (hx : S.sameVisits D ι x x')
    (B : Board V) (W : Item Ω → ℝ) (P : Law (Proposals Ω)) :
    S.inputs D B W P ι x = S.inputs D B W P ι x' ∧
    S.corrections D B W P x ι = S.corrections D B W P x' ι := by
  induction hn : S.rank ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    have he : S.inputs D B W P ι x = S.inputs D B W P ι x' := by
      rw [ho.inputs_eq hi]
      refine sum_congr rfl fun q _ => congrArg (S.tangent D B W ι.1 q * ·)
        (ho.same_added (F := S.corrections D B W P) hi hx (fun j hj => ?_))
      have ht := ho.same_inside hx hj
      have hk := full_keyed (keep_keys ((S.keep_stage D _ q _).2 hj))
      exact (ih _ ((ho.earlier hj).trans_eq hn) hk ht rfl).2
    refine ⟨he,?_⟩
    obtain ⟨a,h⟩ := ι
    simp only [corrections,correction,shift,contribution,nextSignal,Law.center,he]

end Scheme

end LinearCycles.ListChoice
end
