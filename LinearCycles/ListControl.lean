module

public import LinearCycles.HalfCut

/-! From local tests to the degree and cut estimates for one color. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
variable {W : Kernel V} {B τ L p : ℝ} {D : Record.Decoder V}

def Checked (X : Digraph V) (r : ℕ) (F : ℕ) (L B p : ℝ) (Z : Finset V)
    (W : Kernel V) (D : Record.Decoder V) (g : Arc V → ℝ) :=
  ∀ l : Test Z (admissible X r D L B Z W F),
    |(∑ e ∈ mask X r D L W l, g e) - p * ∑ e ∈ mask X r D L W l, W e.1 e.2| ≤
      p * budget X r D L W l / 20

variable {g : Arc V → ℝ}

theorem checked_degree (net : Network X r τ B Z W)
    (h : Checked X r F L B p Z W D g)
    (hτ : τ ≤ 1/10^6) (hb : 0 < B) (hp : 0 < p)
    (v : V) (hv : v ∈ Z) (d : Bool) :
    9/10*(p*B) ≤ (∑ e ∈ node Z W v d, g e) ∧ (∑ e ∈ node Z W v d, g e) ≤ 11/10*(p*B) := by
  have he := h (.inl ⟨v,hv⟩,d)
  change |(∑ e ∈ node Z W v d, g e) - p * (∑ e ∈ node Z W v d, W e.1 e.2)| ≤
    p * (∑ j ∈ Z, W v j)/20 at he
  rw [node_sum v hv d (net.balance v),abs_le] at he
  have hx := mul_le_mul_of_nonneg_right hτ (mul_pos hp hb).le
  obtain ⟨h₁,h₂⟩ := net.degrees v
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ hp.le,mul_pos hp hb]

theorem checked_cut (net : Network X r τ B Z W)
    (hc : Counted X r B L Z W F D) (h : Checked X r F L B p Z W D g)
    (S : Finset V) (hS : S ⊆ Z) (d : Bool) :
    9/20 * (p * cost S Z W) ≤ (∑ e ∈ cut Z W S d, g e) ∧
      (∑ e ∈ cut Z W S d, g e) ≤ 11/20 * (p * cost S Z W) := by
  obtain ⟨J,f,hf,hh⟩ := hc.lists S hS
  have hs : Split X r D L Z W S J f := ⟨fun k hk => (hf k hk).2.2,hh⟩
  let Y := admissible X r D L B Z W F
  have he (k : Finset V) (hk : k ∈ J) :
      |(∑ e ∈ piece X r D L Z W (f k) d, g e) -
        p * (∑ e ∈ piece X r D L Z W (f k) d, W e.1 e.2)| ≤
        p * portion (both X r D (10^9*L) Z (f k)) Z W / 20 := by
    have ha : f k ∈ Y := mem_filter.mpr ⟨mem_univ _,(hf k hk).1,(hf k hk).2.1⟩
    exact h (.inr ⟨_,ha⟩,d)
  have hu :
      |(∑ e ∈ cut Z W S d, g e) - p * (∑ e ∈ cut Z W S d, W e.1 e.2)| ≤
        p * portion (across S) Z W / 20 := by
    rw [← hs.direction d g,← hs.direction d (fun e => W e.1 e.2),Finset.mul_sum,
      ← sum_sub_distrib,← hs.totals,Finset.mul_sum,Finset.sum_div]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
  rw [cut_mass net.balance,both_cost,abs_le] at hu
  constructor <;> linarith

end LinearCycles.Tests
end
