module

public import LinearCycles.FewBids

/-! If an entire specified set is short in one role, the rectangle of all its mandatory partners has an abnormally small count. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (hk : 0 < K)

theorem must_rect (L : Finset (Cell E)) (m₀ : E → Prop) (b : Bool) (A : Finset E)
    (x : E) (hx : x ∈ A) :
    lineAt (rect L b A (univ.filter m₀)) b x = toMust L m₀ b x := by
  ext q
  simp only [mem_line,mem_rect,toMust,mem_filter,mem_univ,true_and]
  by_cases he : endAt b q = x <;> simp [he,hx]

theorem all_short (hh : ∀ x ∈ A, short L m₀ K b x) :
    ((rect L b A (univ.filter m₀)).card:ℝ) ≤ 1/2 * (K*A.card) := by
  rw [← rect_sum]
  have hu : ∀ x ∈ A, ((lineAt (rect L b A (univ.filter m₀)) b x).card:ℝ) ≤ K/2 := by
    intro x hx
    rw [must_rect _ _ _ _ _ hx]
    exact le_of_lt (hh x hx)
  have hs := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul] at hs
  linarith only [hs]

include g hr he hk in
theorem Board.shortage (b : Bool) (ha : A.Nonempty) :
    (independent (bids L hr)).prob (fun z => ∀ x ∈ A, short (offers L z) m₀ K b x) ≤
      2*exp (-(K*A.card/10000)) := by
  refine (smaller_event _ (fun z hh => all_short hh)).trans (g.underflow hr he hk ha ?_)
  intro x _
  have hm := g.degree.lower _ _ (g.opposite b x)
  rw [show (univ.filter m₀) ∩ fiber src dst (!b) (port src dst b x) =
      (fiber src dst (!b) (port src dst b x)).filter m₀ by ext; simp [and_comm]]
  linarith only [hm,g.degree.pos]

end LinearCycles.Cascade
end
