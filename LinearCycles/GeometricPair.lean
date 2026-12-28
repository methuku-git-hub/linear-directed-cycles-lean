module

public import LinearCycles.MiddleGap

/-! The longer side of the split leaves a middle interval of length at
least one third of the word. This gives an exponential charge per slot pair. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {X : Digraph V} {e : V} {Y : List A → V}
variable {a m r : ℕ} {ε b c : ℝ}
variable {B : Finset ℕ} {tag : A → ℕ} {H : ℕ} {α β : ℝ}

theorem gap_choice (hk : 0 < k) (hk' : k < n) (hn : 6 ≤ n) :
    ∃ a m r : ℕ, a+m+r = n ∧ 0 < a ∧ 0 < r ∧ (k = a ∨ k = a+m) ∧ n ≤ 3*m := by
  by_cases h : 2*k ≤ n
  · exact ⟨k,n-k-1,1,by omega⟩
  exact ⟨1,k-1,n-k,by omega⟩

theorem gap_exponent (ha : 0 < α) (hβ : β ≤ α/2000) (hn : n ≤ 3*m) :
    exp (-(α*m)/100) * (2*exp (2*β*n)) * 2 ≤ 4 * exp (-(α*n)/500) := by
  have hh : (n:ℝ) ≤ 3*m := by exact_mod_cast hn
  rw [show exp (-(α*m)/100) * (2*exp (2*β*n)) * 2 =
    4 * (exp (-(α*m)/100) * exp (2*β*n)) by ring,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh ha.le,mul_le_mul_of_nonneg_right hβ
    (Nat.cast_nonneg (α := ℝ) n),show 0 ≤ α*n by positivity]

variable {D}

theorem geometric_pair (hf : D.Framed X e) (ht : VertexTransitive X)
    (hd : D.TagData α H B tag) (hβ : β ≤ α/2000)
    (hn : 6 ≤ n) (hl : ∀ l, n ≤ 3*l → Long α l)
    (hb : D.Before ε n) (he : ε ≤ 1/2) (hk : 0 < k) (hk' : k < n)
    (hy : D.LastSlot X e Y) (S : List A → Finset V)
    (hs : ∀ x y : List A, 0 < x.length → S (x++y) = S x)
    (hv : ∀ x, ((S x).card : ℝ) ≤ 2*exp (2*β*n)) :
    avg D.law n (D.meets S Y) ≤
      (4 * exp (-(α*n)/500)) * D.sigma k * D.sigma (n-k) := by
  obtain ⟨a,m,r,hsum,ha,hr,hsplit,hm⟩ := gap_choice hk hk' hn
  have hb' : D.Before ε (m+1) := fun i hi => hb i (by omega)
  have hu := gap_bound hf ht hsum ha (by omega : 0 < m) hr hy S hs hv
    (exp_pos _).le (atom hf ht hd (hl m hm) hb' he)
  have hv' := D.compare_split hsum ha hr hsplit hb he
  have hp (j : ℕ) : 0 ≤ D.sigma j := total_nonneg _ D.test_unit _
  refine hu.trans ((mul_le_mul_of_nonneg_left hv' (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gap_exponent hd.alpha hβ hm) (hp _)) (hp _)

end LinearCycles.Intervals.Model
end
