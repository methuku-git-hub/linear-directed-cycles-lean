module

public import LinearCycles.InfluenceRule

/-! The vector attached to an insertion controls its size and the absolute value of the resulting correction on every outcome. -/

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
variable [Fintype V]

theorem combine_tally (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (a : V × V) (H₁ : Item Ω → Retained V) (b₁ : Key V → V → ℝ)
    (P : Law (Proposals Ω)) (x : Proposals Ω) :
    D.tally P (S.combine D B W a H₁ b₁) x =
      12 * ∑ q ∈ S.rows D a, S.tangent D B W a q * D.tally P ((H₁ q).vector b₁) x := by
  unfold combine
  rw [tally_mul,tally_sum]
  simp only [tally_mul]

theorem combine_bound (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q)
    (he : ∀ q ∈ S.rows D a, |r₁ q| ≤ 2 * D.tally P ((H₁ q).vector b₁) x) :
    |∑ q ∈ S.rows D a, S.tangent D B W a q * r₁ q| ≤
      D.tally P (S.combine D B W a H₁ b₁) x / 6 := by
  rw [combine_tally]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := sum_le_sum (s := S.rows D a) fun q hq =>
    mul_le_mul_of_nonneg_left (he q hq) (tangent_nn hB hw S D a q)
  simp only [mul_left_comm _ (2:ℝ),← Finset.mul_sum] at hh
  simp only [abs_mul,abs_of_nonneg (tangent_nn hB hw S D a _)]
  linarith only [hh]

theorem input_bound_of (ho : S.Ordered) (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q)
    (hi : S.keyed ι)
    (he : ∀ j, S.keyed j → S.rank j < S.rank ι → ∀ x,
      |S.corrections D B W P x j| ≤ D.tally P (S.vectors D B W j) x) (x : Proposals Ω) :
    |S.inputs D B W P ι x| ≤ D.tally P (S.vectors D B W ι) x / 6 := by
  rw [ho.inputs_eq hi,ho.vector_eq hi]
  refine combine_bound hB hw fun q _ => ?_
  exact Retained.added_bound (stage_mono (ho.lower _ (mem_filter.mp hi.2).1).le)
    (fun j hj => he j (full_keyed (interval_earlier ho hj).1) (interval_earlier ho hj).2 x) q

theorem correction_bound (ho : S.Ordered) (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q)
    (D : Lists I V Ω) (P : Law (Proposals Ω)) (hi : S.keyed ι) (x : Proposals Ω) :
    |S.corrections D B W P x ι| ≤ D.tally P (S.vectors D B W ι) x := by
  induction hn : S.rank ι using Nat.strong_induction_on generalizing ι x with
  | h n ih =>
    have hh := input_bound_of (D := D) (P := P) ho hB hw hi
      (fun j hj hl y => ih _ (hl.trans_eq hn) hj y rfl)
    have ht := center_input (vectors_nn ho hB hw D hi) hh x
    have hp : 0 < (ι.2:ℝ) := zero_lt_one.trans_le (level_one (mem_filter.mp hi.2).1)
    exact (Feedback.adjust_bound (by positivity : 0 < (ι.2:ℝ)^2) (B.signal ι.1 ι.2)
      (P.center (S.inputs D B W P ι) x)).trans ht

end Scheme

end LinearCycles.ListChoice
end
