module

public import LinearCycles.TestScope

/-! Explicit sizes for the local lemma. At the fixed scale pB = L³,
where L can be chosen arbitrarily large before the graph is given. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
variable {W : Kernel V} {L B τ p : ℝ}

theorem enough_volume (hL : 10^18 ≤ L) :
    10^12*L * (20000*(6*L+5)) ≤ L^3 := by
  have h₀ : 0 ≤ L := by linarith
  have hx := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
  nlinarith [mul_le_mul_of_nonneg_right hL h₀]

theorem mass (net : Network X r τ B Z W)
    (hτ : τ ≤ 1/10^6) (hB : 0 < B) (hL : 10^18 ≤ L)
    (D : Record.Decoder V)
    (l : Test Z (admissible X r D L B Z W F)) :
    B * (places l).card ≤ 10^12*L * budget X r D L W l := by
  rcases l with ⟨i|a,d⟩
  · simp only [places,Sum.elim_inl,card_singleton,Nat.cast_one,mul_one,budget]
    have he : B/2 ≤ (∑ j ∈ Z, W i.val j) := by
      nlinarith [(net.degrees i.val).1]
    have hl : 2 ≤ 10^12*L := by linarith
    nlinarith
  exact (mem_filter.mp a.property).2.2

theorem threshold (net : Network X r τ B Z W)
    (hτ : τ ≤ 1/10^6) (hB : 0 < B) (hL : 10^18 ≤ L) (hp : 0 < p) (hd : L^3 ≤ p*B)
    (D : Record.Decoder V) (l : Test Z (admissible X r D L B Z W F)) :
    20000*(6*L+5)*(places l).card ≤ p * budget X r D L W l := by
  have hl : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 10^12*L by positivity)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((enough_volume hL).trans hd)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc p,mul_left_comm (10^12*L)]
  exact mul_le_mul_of_nonneg_left (mass net hτ hB hL D l) hp.le

end LinearCycles.Tests
end
