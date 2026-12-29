module

public import LinearCycles.CorrectionBound

/-! The same estimates apply to the final insertion and give an influence bound on every numerator, before or after omissions. -/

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
variable (ho : S.Ordered) (hb : B.Admissible) (hw : ∀ q, 0 ≤ W q)
include ho hb hw

omit [DecidableEq I] in
theorem tail_nn (D : Lists I V Ω) (a : V × V) (v : V) : 0 ≤ S.tailVector D B W a v :=
  combine_nn hb hw (fun _ _ _ hj => vectors_nn ho hb hw D (full_keyed (distant_full hj))) v

omit [DecidableEq I] in
theorem list_nn (D : Lists I V Ω) (q : Item Ω) (v : V) : 0 ≤ S.listVector D B W q v :=
  Retained.vector_nn (fun _ hj => vectors_nn ho hb hw D (full_keyed hj)) v

variable [Fintype V]

theorem input_bound (hi : S.keyed ι) (D : Lists I V Ω) (P : Law (Proposals Ω)) (x : Proposals Ω) :
    |S.inputs D B W P ι x| ≤ D.tally P (S.vectors D B W ι) x / 6 :=
  input_bound_of ho hb hw hi (fun _ hj _ => correction_bound ho hb hw D P hj) x

theorem tail_bound (D : Lists I V Ω) (P : Law (Proposals Ω)) (a : V × V) (x : Proposals Ω) :
    |S.lastInput D B W P a x| ≤ D.tally P (S.tailVector D B W a) x / 6 := by
  refine combine_bound hb hw fun q _ => ?_
  exact Retained.added_bound (S.keep_stage D a q S.height)
    (fun j hj => correction_bound ho hb hw D P (full_keyed (distant_full hj)) x) q

theorem list_dominates (D : Lists I V Ω) (P : Law (Proposals Ω)) (q : Item Ω) :
    (S.full D q).Dominated D q (S.corrections D B W P) (D.tally P (S.listVector D B W q)) :=
  Retained.dominates (fun _ hj => vectors_nn ho hb hw D (full_keyed hj))
    (fun _ hj => correction_bound ho hb hw D P (full_keyed hj)) q

theorem input_moment (hi : S.keyed ι)
    (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ)
    (hu : 0 ≤ u) (ht : 0 ≤ θ) (hv : ∀ i a, D.offerValue (S.vectors D B W ι) i a ≤ u)
    (hm : ∑ v, S.vectors D B W ι v ≤ μ) :
    (independent Λ).mean (fun x => (S.inputs D B W (independent Λ) ι x)^2) ≤
      u*θ*μ + 4*θ^2*μ^2 := by
  refine le_trans (input_square ?_) (tally_square (vectors_nn ho hb hw D hi) hu ht hv hl hm)
  intro x
  have hh := input_bound ho hb hw hi D (independent Λ) x
  linarith only [hh,abs_nonneg (S.inputs D B W (independent Λ) ι x)]

theorem tail_moment (a : V × V) (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ)
    (hu : 0 ≤ u) (ht : 0 ≤ θ) (hv : ∀ i o, D.offerValue (S.tailVector D B W a) i o ≤ u)
    (hm : ∑ v, S.tailVector D B W a v ≤ μ) :
    (independent Λ).mean (fun x => (S.lastInput D B W (independent Λ) a x)^2) ≤
      u*θ*μ + 4*θ^2*μ^2 := by
  refine le_trans (input_square ?_) (tally_square (tail_nn ho hb hw D a) hu ht hv hl hm)
  intro x
  have hh := tail_bound ho hb hw D (independent Λ) a x
  linarith only [hh,abs_nonneg (S.lastInput D B W (independent Λ) a x)]

end Scheme

end LinearCycles.ListChoice
end
