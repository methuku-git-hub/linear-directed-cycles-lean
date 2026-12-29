module

public import LinearCycles.CutPayment

/-! Two ways to pay for removed row weight. A high row price pays directly. An erased rectangle can instead route the removed weight proportionally to column masses. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Capacity
variable {R C : Type} [Fintype R] [Fintype C] {D E : Capacity R C} {k : Cut R C}
    {r : R} {c : C}

variable {w : R → ℝ} {b : C → ℝ} {η : ℝ}

theorem direct_drop (hr : ∀ r, E.row r + w r ≤ D.row r)
    (hd : ∀ r, E.direct r + w r ≤ D.direct r)
    (hl : ∀ r c, E.link r c ≤ D.link r c) (hc : ∀ c, E.column c ≤ D.column c) :
    E.minimum + (∑ r, w r) ≤ D.minimum := by
  have hp : D.Pays E w (fun _ _ => 0) :=
    ⟨fun _ _ => le_rfl,fun r => by simpa using hr r,hd,fun r c => by simpa using hl r c,
      fun c => by simpa using hc c⟩
  simpa using hp.drop

theorem rectangle_drop (hw : ∀ r, 0 ≤ w r) (hb : ∀ c, 0 ≤ b c)
    (hp : 0 < ∑ c, b c) (hu : ∑ r, w r ≤ η * ∑ c, b c)
    (hr : ∀ r, E.row r + w r ≤ D.row r) (hd : ∀ r, E.direct r ≤ D.direct r)
    (hl : ∀ r c, E.link r c + w r * b c / (∑ c, b c) ≤ D.link r c)
    (hc : ∀ c, E.column c + η * b c ≤ D.column c) :
    E.minimum + (∑ r, w r) ≤ D.minimum := by
  let f := fun r c => w r * b c / ∑ j, b j
  have he (r) : ∑ c, f r c = w r := by
    unfold f
    rw [← Finset.sum_div,← Finset.mul_sum,mul_div_cancel_right₀ _ hp.ne']
  have hf (c) : ∑ r, f r c ≤ η * b c := by
    unfold f
    rw [← Finset.sum_div,← Finset.sum_mul,div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hu (hb c)).trans_eq (by ring)
  have hpay : D.Pays E (fun _ => 0) f :=
    ⟨fun r c => div_nonneg (mul_nonneg (hw r) (hb c)) hp.le,
      fun r => by rw [he,zero_add]; exact hr r,fun r => by simpa using hd r,hl,
      fun c => (add_le_add le_rfl (hf c)).trans (hc c)⟩
  simpa only [he,zero_add] using hpay.drop

def mass (D : Capacity R C) := ∑ r, D.row r

def total (D : Capacity R C) := (D.mass-1)^2 / 2 + D.minimum

theorem mass_range (hd : D.Nonnegative) (hu : D.total ≤ 15/1000) :
    8/10 ≤ D.mass ∧ D.mass ≤ 12/10 := by
  unfold total at hu
  constructor <;> nlinarith only [hu,hd.minimum]

theorem value_bound (D : Capacity R C) : D.minimum ≤ D.total :=
  le_add_of_nonneg_left (by positivity)

theorem total_drop (he : E.Nonnegative) (hw : ∀ r, 0 ≤ w r)
    (hr : ∀ r, E.row r + w r = D.row r)
    (hd : E.minimum + (∑ r, w r) ≤ D.minimum) : E.total ≤ D.total := by
  have hh : E.mass + (∑ r, w r) = D.mass := by
    rw [mass,mass,← sum_add_distrib]
    exact sum_congr rfl fun r _ => hr r
  have hn : 0 ≤ E.mass := sum_nonneg fun r _ => he.1 r
  have hp : 0 ≤ ∑ r, w r := sum_nonneg fun r _ => hw r
  unfold total
  rw [← hh]
  linarith only [hd,mul_nonneg hn hp,sq_nonneg (∑ r, w r)]

end Capacity

end LinearCycles.ListChoice
end
