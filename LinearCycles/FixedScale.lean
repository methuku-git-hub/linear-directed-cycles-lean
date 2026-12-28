module

public import LinearCycles.TwoScales
public import LinearCycles.SmallGrowth
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Fixed-scale trichotomy. The quantifiers place both u and the linear
fraction before the order and graph. The other two alternatives are the
inputs to the walk construction. -/

@[expose] public section
open DirectedCycles Real
namespace LinearCycles

theorem scale_exists (N : ℕ) : ∃ u ≥ N, Scale u := by
  let v := 10^10 + N
  have hv : 10^10 ≤ v := Nat.le_add_right _ _
  have hp : 0 < v := by omega
  have h8 : v ≤ v^8 := (pow_one v).symm.le.trans (Nat.pow_le_pow_right hp (by decide))
  have hl := hv.trans h8
  refine ⟨v^8, le_trans (Nat.le_add_left _ _) h8,hl,?_,?_⟩
  · have h : (3:ℝ) ≤ ((v^8:ℕ):ℝ) := by exact_mod_cast (by omega : 3 ≤ v^8)
    exact (le_log_iff_exp_le (by positivity)).mpr (exp_one_lt_three.le.trans h)
  rw [Nat.cast_pow,log_pow]
  norm_num
  have h1 : 0 ≤ log v := log_nonneg (by exact_mod_cast hp)
  have hr : (10:ℝ)^10 ≤ v := by exact_mod_cast hv
  have hh : 20000 * (8 * log v) ≤ (v:ℝ)^2 := by
    have h0 := log_le_sub_one_of_pos (by positivity : 0 < (v:ℝ))
    nlinarith
  exact (pow_le_pow_left₀ (by positivity) hh 4).trans_eq (by ring)

def SlowViolation {V : Type} (X : Digraph V) (e : V) (u : ℕ) : Prop :=
  ∃ r : ℕ, u^12 ≤ r ∧ r < u^60 ∧ growth X e (r+1) - growth X e r ≤ 1/10^6 ∧
    2 * log (10*r : ℝ) + 11 * log (budget X e u r) <
    2 * growth X e r - growth X e (2*r)

/-- With H = u^60 and x = u^40, H is exactly x^(3/2). -/
theorem fixed_scale :
    ∃ u₀ : ℕ, ∀ u ≥ u₀, Scale u → ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (∃ C : Cycle X, δ * (Nat.card V : ℝ) ≤ C.length) ∨
        exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60)) ∨ SlowViolation X e u := by
  obtain ⟨K,s₀,_,hg⟩ := small_growth_nat
  refine ⟨max K s₀,?_⟩
  intro u hu h
  obtain ⟨M,hM,hcy⟩ := hg (u^11) ((le_max_right _ _).trans (hu.trans (h.self_le 11 (by decide))))
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  refine ⟨(M : ℝ)⁻¹,inv_pos.mpr hMp,?_⟩
  intro V _ X e hn hc ht
  by_cases he : exp ((u:ℝ)^40) < Nat.card (relationBall X e (u^60))
  · exact Or.inr (Or.inl he)
  by_cases hv : SlowViolation X e u
  · exact Or.inr (Or.inr hv)
  have hs : SlowBounds X e u := by
    intro r hr hr' hd
    exact le_of_not_gt (fun hl => hv ⟨r,hr,hr',hd,hl⟩)
  have hp : 0 < (Nat.card (relationBall X e (u^60)) : ℝ) := by
    exact_mod_cast (relationBall_card_bounds X e _).1
  have hH : growth X e (u^60) ≤ (u:ℝ)^40 :=
    (log_le_iff_le_exp hp).mpr (le_of_not_gt he)
  have hb := h.cubic ht hH hs
  have hk : K ≤ u := (le_max_left _ _).trans hu
  obtain ⟨C,hC⟩ := hcy V X e hn hc ht ((Nat.mul_le_mul hb hk).trans_eq (by ring))
  exact Or.inl ⟨C,(inv_mul_le_iff₀ hMp).mpr (by exact_mod_cast hC)⟩

end LinearCycles
