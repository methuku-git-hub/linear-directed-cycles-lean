module

public import LinearCycles.PairOrbit
public import LinearCycles.TerminalBlock

/-! A uniform frame cancels the factor of the graph order, even for
a test on an ordered pair of specified vertices. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Tests Model
variable {A : Type} [Fintype A] (D : Model A V) (n : ℕ) (X : Digraph V) (e a b : V)

def pairValue (x : List A) := orbitPair X e (D.last x) a b

def pairProbe (g : Aut X) (x : List A) :=
  if g • e = a ∧ g • D.last x = b then weight D.test x else 0

theorem pair_probe (x : List A) :
    insertTest D.test (pairValue D X e a b) x =
      Fintype.card V * (flat (Aut X)).mean (fun g => pairProbe D X e a b g x) := by
  unfold insertTest pairValue orbitPair Law.prob
  rw [mul_left_comm,← Law.scale]
  congr 1
  apply Law.congr
  intro g _
  unfold pairProbe
  by_cases he : g • e = a ∧ g • D.last x = b <;> simp [he]

theorem pair_formula : avg D.law n (insertTest D.test (pairValue D X e a b)) =
    Fintype.card V * (flat (Aut X)).mean fun g =>
      if g • e = a then D.entry n (g⁻¹ • b) else 0 := by
  have hh (g : Aut X) : avg D.law n (pairProbe D X e a b g) =
      if g • e = a then D.entry n (g⁻¹ • b) else 0 := by
    by_cases he : g • e = a
    · rw [ite_eq_left he]
      apply avg_congr
      intro x _
      simp [pairProbe,he,atEnd,eq_inv_smul_iff]
    rw [ite_eq_right he,← avg_const D.law n 0]
    exact avg_congr _ fun _ _ => by simp [pairProbe,he]
  unfold avg
  simp_rw [pair_probe]
  rw [Law.scale,exchange]
  congr 1
  exact Law.congr _ fun g _ => hh g

theorem orbit_bound (ht : VertexTransitive X) {t : ℝ} (h : ∀ v, D.entry n v ≤ t) :
    avg D.law n (insertTest D.test (pairValue D X e a b)) ≤ t := by
  rw [pair_formula]
  have he := root_uniform ht e a
  refine le_trans ?_ (show (Fintype.card V:ℝ) *
    ((flat (Aut X)).prob (fun g => g • e = a)*t) = t by rw [← mul_assoc,he,one_mul]).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Law.prob,← Law.scale_right]
  apply Law.mono
  intro g
  by_cases hv : g • e = a
  · simpa [hv] using h (g⁻¹ • b)
  simp [hv]

end LinearCycles.Pieces
end
