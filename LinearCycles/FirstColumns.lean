module

public import LinearCycles.InitialLocal

/-! Sum the initial charges over the first copy of the columns, using only two covering balls for the contribution of the end sites. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}
variable {T : I → V → ℝ} {N K B₁ d D₂ : ℕ} {p y c₀ M₁ : ℝ} {τ : I → ℝ}
  {Z : V × V → ℕ → ℝ} {H : Finset (I × I)} {f : ∀ i, Ω i}
  {s' : State I V Ω} {J : Finset I}
variable {J₀ : ℕ} {u w α β : ℝ} {A : ℝ}
open Filter

theorem tiny_cost {x : ℝ} {m b : ℕ} (hx : 1000 ≤ x) (hk : m+3 ≤ b) :
    x^m * (10 / x^b) ≤ 1/100000 := by
  have hp : 0 < x := by linarith only [hx]
  have hh := pow_le_pow_right₀ (show 1 ≤ x by linarith only [hx]) hk
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hx 3) (show 0 ≤ x^m by positivity)
  rw [pow_add] at hh
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hh,hu,pow_nonneg hp.le m]

theorem local_columns_eq (L : Limits I V) (S : Scheme V) (D : Lists I V Ω)
    (s : State I V Ω) (N : ℕ) (β : ℝ) (q : Item Ω) (i : I) :
    (∑ t, family s.item i t * (L.localRate D i q t * exp (β*S.interaction D N q t))) =
      ∑ v ∈ D.foot q, 2 / L.cap i v * ∑ t ∈ siteRows D i v, tilted S D s N β q t := by
  simp only [localRate,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [siteRows,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases hi : t.1 = i <;> by_cases hv : v ∈ D.foot t <;>
    simp [family,hi,hv,tilted]
  ring

theorem Start.local_columns (hs : L.Start S D s N K J₀ D₂ c₀ α) (q : Item Ω) (i : I) :
    (∑ t, family s.item i t * (L.localRate D i q t *
      exp (firstSlope D₂ α*S.interaction D N q t))) ≤ 2/100000 := by
  rw [local_columns_eq,← sum_filter_add_sum_filter_not _ (· ∈ D.ends i)]
  have ht := tiltCap_pos N
  have hp := hs.pos
  refine le_trans (add_le_add
    (sum_le_sum fun v hv => hs.local_end q (mem_filter.mp hv).2)
    (sum_le_sum fun v hv => hs.local_bulk q (mem_filter.mp hv).2)) ?_
  simp only [sum_const,nsmul_eq_mul]
  have he := (mul_le_mul_of_nonneg_right (hs.ends q i)
    (show 0 ≤ 10/(tiltCap N)^4 by positivity)).trans
    (by simpa only [pow_one] using tiny_cost (m := 1) (b := 4) hs.enough (by decide))
  have hb := (mul_le_mul_of_nonneg_right
    (show (((D.foot q).filter (fun v => ¬v ∈ D.ends i)).card:ℝ) ≤ (N:ℝ)^2 from
      (Nat.cast_le.mpr (card_filter_le _ _)).trans (hs.short.length q.1 q.2)) (by positivity : 0 ≤ 10/(N:ℝ)^6)).trans
      (tiny_cost hs.large (by decide))
  linarith only [he,hb]

end Limits

end LinearCycles.ListChoice
end
