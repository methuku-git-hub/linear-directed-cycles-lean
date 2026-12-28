module

public import LinearCycles.Load

/-! Sufficient load bounds on the actual surviving tests at an arc. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} {R : Bool → Finset (Arc V)}

structure Paid (X : Digraph V) (d : ℝ) (point : Active R → V)
    (s : Active R → Active R → Set V) (H : Active R → Finset (TestId V))
    (w : TestId V → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  small : ∀ e, (∑ i ∈ H e, w i) < 1
  single : ∀ (e : Active R) (q : Cell (Active R)), Occupies q e → q ∈ cells start finish → failed X point s q →
    singleId q ∈ H e ∧ 10^6 / d ≤ w (singleId q)
  double : ∀ (e : Active R) (q q' : Cell (Active R)), Occupies q e → q ∈ cells start finish → q' ∈ overlaps start finish s q →
    doubleId (q,q') ∈ H e ∧ 10^12 / d^2 ≤ w (doubleId (q,q'))

variable {d : ℝ} {X : Digraph V} {point : Active R → V} {s : Active R → Active R → Set V}
  {H : Active R → Finset (TestId V)} {w : TestId V → ℝ}

theorem Paid.few (h : Paid X d point s H w) (hd : 0 < d)
    (e : Active R) (E : Finset (Cell (Active R)))
    (he : ∀ q ∈ E, q ∈ cells start finish ∧ Occupies q e) :
    Few start finish X point s d E := by
  constructor
  · have hf := price_count (E.filter (failed X point s)) singleId single_inj h.pos
      (h.small e) (c := 10^6/d) (by
        intro i hi
        obtain ⟨hi,hf⟩ := mem_filter.mp hi
        exact h.single e i (he i hi).2 (he i hi).1 hf)
    rw [← mul_div_assoc,div_lt_iff₀ hd] at hf
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hf := price_count (incidents E s) doubleId double_inj h.pos
    (h.small e) (c := 10^12/d^2) (by
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_incidents.mp hij
      exact h.double e i j (he i hi).2 (he i hi).1 hj)
  rw [incidents_count,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hf
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem paid_tour [Fintype V] {r : ℕ} {τ B p : ℝ} {Z : Finset V} {W : Kernel V}
    (net : Network X r τ B Z W) (hr : Sampled Z W B p R)
    (hτ : τ ≤ 1/10^6) (hb : 0 < B) (hp : 0 < p)
    (hd : 10^6 ≤ p*B) (hn : 4 ≤ p * Nat.card V / 2)
    (hw : Paid X (p*B) point s H w) :
    ∃ C : Cycle X, p * Nat.card V / 2 ≤ C.length := by
  let A := bad start finish X point s (p*B)
  refine cycle_at_scale hr net hτ hb hp hd hn point s A ?_ ?_ ?_ ?_
  · intro i
    refine few_row _ _ _ _ _ hd i (hw.few (by positivity) i _ ?_)
    intro q hq
    obtain ⟨h,e⟩ := (at_row _ _ _).mp hq
    exact ⟨h,Or.inl e.symm⟩
  · intro i
    refine few_col _ _ _ _ _ hd i (hw.few (by positivity) i _ ?_)
    intro q hq
    obtain ⟨h,e⟩ := (at_col _ _ _).mp hq
    exact ⟨h,Or.inr e.symm⟩
  · intro q hq ha
    have h₁ : q.1 ≠ q.2 := fun e => ha ((mem_bad _ _ _ _ _ _ _).mpr ⟨hq,Or.inl e⟩)
    exact ⟨h₁,by_contra fun h => ha ((mem_bad _ _ _ _ _ _ _).mpr ⟨hq,Or.inr (Or.inl ⟨h₁,h⟩)⟩)⟩
  intro q hq ha
  exact le_of_not_gt fun h => ha ((mem_bad _ _ _ _ _ _ _).mpr ⟨hq,Or.inr (Or.inr h)⟩)

end LinearCycles.Tests
end
