module

public import LinearCycles.PriceWitness

/-! A root reached within k steps specifies at most exponentially many possible lists. The lower bound on witness size absorbs the volume of the starting ball. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {L V : Type} {J : L → Finset E} {t : L → ℝ} {src dst : E → V}
  {D R ℓ : ℝ}

structure CountData [Fintype L] (N : E → Finset E) (J : L → Finset E) (t : L → ℝ)
    (d : ℕ) (R ℓ : ℝ) : Prop where
  scale : 1 ≤ ℓ
  rate : 0 ≤ R
  span : 3*(3*10^12+(d:ℝ)) ≤ exp R
  degree : ∀ x, (N x).card ≤ d
  size : ∀ l, (J l).card ≤ 3*10^12*t l
  floor : ∀ l, ℓ ≤ t l
  number : ∀ x (k : ℕ), ((univ.filter fun l => x ∈ J l ∧ t l ≤ k).card:ℝ) ≤ exp (7*k)

variable [Fintype L] (g : CountData N J t d R ℓ)

include g in
theorem CountData.starts (hk : ℓ ≤ k) (hU : (U.card:ℝ) ≤ exp (2*ℓ)*d) :
    ((surround N U k).card:ℝ) ≤ exp ((2+2*R)*k) := by
  have he : (d:ℝ)+1 ≤ exp R := by linarith only [g.span,Nat.cast_nonneg (α := ℝ) d]
  have h₁ := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans he
  refine le_trans (Nat.cast_le.mpr (surround_le g.degree U k)) ?_
  push_cast
  refine (mul_le_mul (hU.trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le))
    (pow_le_pow_left₀ (by positivity) he k) (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith [g.scale,g.rate]

include g in
theorem CountData.lists (hk : ℓ ≤ k) (hU : (U.card:ℝ) ≤ exp (2*ℓ)*d)
    (S : Finset L) (hs : ∀ l ∈ S, (∃ x ∈ surround N U k, x ∈ J l) ∧ t l ≤ k) :
    (S.card:ℝ) ≤ exp ((9+2*R)*k) := by
  rw [show (9+2*R)*(k:ℝ) = (2+2*R)*k + 7*k by ring]
  refine exp_price (fun l x => x ∈ J l) (fun l hl => (hs l hl).1)
    (g.starts hk hU) (fun x _ => ?_)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (g.number x k)
  intro l hl
  simp only [mem_filter] at hl
  exact mem_filter.mpr ⟨mem_univ _,hl.2,(hs l hl.1).2⟩

end LinearCycles.Cascade
end
