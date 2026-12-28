module

public import LinearCycles.Exponential

/-! The transport concentration lemma. Coordinates for the steps are numbered
from 0, so the cost for the step from j to j+1 is a i j. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open Finset Real
open scoped Classical

/-- The kernel at time j takes conditional expectation given the current
history. The flag ok records that all preceding bounds hold. -/
structure Transport (Ω ν : Type) [Fintype Ω] [Fintype ν] (n : ℕ) (L U b C : ℝ) where
  p : Law Ω
  K : ℕ → Ω → Law Ω
  m : ν → ℕ → Ω → ℝ
  a : ν → ℕ → ℝ
  ok : ℕ → Ω → Prop
  mean : ∀ j < n, ∀ f, p.mean (fun x => (K j x).mean f) = p.mean f
  hist : ∀ j < n, ∀ x y, (K j x).mass y ≠ 0 →
    ((ok (j+1) y → ok j x) ∧ ∀ k ≤ j, (ok k y ↔ ok k x) ∧ ∀ i, m i k y = m i k x)
  nonneg : ∀ i j x, 0 ≤ m i j x
  initial : ∀ x, (∑ i, m i 0 x) ≤ U
  cost : ∀ i j, 0 ≤ a i j
  budget : ∀ i, ∑ j ∈ range n, a i j ≤ L
  mart : ∀ j < n, ∀ x, ok j x → ∀ i, (K j x).mean (m i (j+1)) = m i j x
  variation : ∀ j < n, ∀ x, ok j x → ∀ i,
    (K j x).mean (fun y => |m i (j+1) y - m i j x|) ≤ C*a i j*m i j x
  jump : ∀ j < n, ∀ x, ok j x → ∀ y, (K j x).mass y ≠ 0 →
    ∑ i, |m i (j+1) y - m i j x| ≤ b

namespace Transport
variable {Ω ν : Type} [Fintype Ω] [Fintype ν] {n : ℕ} {L U b C : ℝ}
  (T : Transport Ω ν n L U b C)

def M (j : ℕ) (x : Ω) := ∑ i, T.m i j x
def rem (i : ν) (j : ℕ) := ∑ k ∈ Ico j n, T.a i k
def D (α : ℝ) (j : ℕ) (x : Ω) := α * ∑ i, T.rem i j * T.m i j x
def V (σ α : ℝ) (j : ℕ) (x : Ω) := σ * T.M j x + T.D α j x
def Z (σ α θ : ℝ) (j : ℕ) (x : Ω) :=
  exp (θ * (T.V σ α j x - T.V σ α 0 x))
def hit (σ t : ℝ) (j : ℕ) (x : Ω) := t ≤ σ * (T.M j x - T.M 0 x)

theorem rem_nonneg (i : ν) (j : ℕ) : 0 ≤ T.rem i j :=
  sum_nonneg fun k _ => T.cost i k

theorem rem_le (i : ν) (j : ℕ) : T.rem i j ≤ L := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => T.cost i k)) (T.budget i)
  exact fun k hk => mem_range.mpr (mem_Ico.mp hk).2

theorem rem_step (i : ν) (j : ℕ) (hj : j < n) :
    T.rem i j = T.a i j + T.rem i (j+1) := by
  unfold rem
  rw [sum_Ico_eq_sub _ hj.le,sum_Ico_eq_sub _ hj,sum_range_succ]; ring

theorem D_nonneg {α : ℝ} (h : 0 ≤ α) (j : ℕ) (x : Ω) : 0 ≤ T.D α j x :=
  mul_nonneg h (sum_nonneg fun i _ => mul_nonneg (T.rem_nonneg i j) (T.nonneg i j x))

theorem D_start {α : ℝ} (h : 0 ≤ α) (hl : 0 ≤ L) (x : Ω) : T.D α 0 x ≤ α * (L*U) := by
  apply mul_le_mul_of_nonneg_left _ h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.initial x) hl)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (T.rem_le i 0) (T.nonneg i 0 x)

theorem V_step (σ α : ℝ) (j : ℕ) (hj : j < n) (x y : Ω) :
    T.V σ α (j+1) y - T.V σ α j x =
    (∑ i, (σ + α*T.rem i (j+1))*(T.m i (j+1) y - T.m i j x)) -
      α * ∑ i, T.a i j * T.m i j x := by
  simp only [V,M,D,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [T.rem_step i j hj]; ring

theorem past (j : ℕ) (hj : j < n) (x y : Ω) (hy : (T.K j x).mass y ≠ 0)
    (k : ℕ) (hk : k ≤ j) :
    T.M k y = T.M k x ∧ ∀ α, T.D α k y = T.D α k x := by
  have h := ((T.hist j hj x y hy).2 k hk).2
  simp only [M,D,h,and_self,forall_const]

theorem drift {σ α θ : ℝ} (hs : |σ| ≤ 1) (hα : 0 ≤ α) (hl : α*L ≤ 1)
    (hb : 0 ≤ b) (ht : 0 ≤ θ) (htb : θ*(2*b) ≤ 1) (ha : 4*C*b*θ ≤ α)
    (j : ℕ) (hj : j < n) (x : Ω) (ho : T.ok j x) :
    (T.K j x).mean (T.Z σ α θ (j+1)) ≤ T.Z σ α θ j x := by
  have hk (i : ν) : |σ + α*T.rem i (j+1)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hα (T.rem_nonneg i _))]
    linarith [mul_le_mul_of_nonneg_left (T.rem_le i (j+1)) hα]
  have hmg := (T.K j x).mgf_sum
    (fun i y => T.m i (j+1) y - T.m i j x) (fun i => σ + α*T.rem i (j+1))
    (fun i => T.a i j * T.m i j x) hk
    (fun i => mul_nonneg (T.cost i j) (T.nonneg i j x))
    (by intro i; rw [Law.minus,T.mart j hj x ho i,Law.mean_const,sub_self])
    (by intro i; rw [← mul_assoc]; exact T.variation j hj x ho i)
    (T.jump j hj x ho) hb ht htb ha
  have h0 : 0 ≤ T.Z σ α θ j x := (exp_pos _).le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmg h0).trans_eq (mul_one _))
  rw [← Law.scale]
  apply Law.mono_support
  intro y hy
  rw [← T.V_step σ α j hj x y,Z,Z,← exp_add]
  have hp := T.past j hj x y hy 0 (Nat.zero_le _)
  have he : T.V σ α 0 y = T.V σ α 0 x := by rw [V,V,hp.1,hp.2]
  rw [he]
  exact le_of_eq (congrArg exp (by ring))


theorem one_side {σ α θ t : ℝ} (hs : |σ| ≤ 1) (hα : 0 ≤ α) (hl : α*L ≤ 1)
    (hb : 0 ≤ b) (ht : 0 ≤ θ) (htb : θ*(2*b) ≤ 1) (ha : 4*C*b*θ ≤ α)
    (hL : 0 ≤ L) (ht' : α*(L*U) ≤ t/2) :
    T.p.prob (Law.crossed T.ok (T.hit σ t) n) ≤ exp (-(θ*(t/2))) := by
  rw [exp_neg,← one_div]
  refine T.p.maximal T.K n _ _ (T.Z σ α θ) _ (exp_pos _) T.mean ?_
    (fun _ _ _ => (exp_pos _).le) ?_ ?_ (T.drift hs hα hl hb ht htb ha)
  · intro j hj x y hy
    refine ⟨(T.hist j hj x y hy).1, fun k hk =>
      ⟨((T.hist j hj x y hy).2 k hk).1, ?_⟩⟩
    rw [hit,hit,(T.past j hj x y hy k hk).1,(T.past j hj x y hy 0 (Nat.zero_le _)).1]
  · intro x; simp [Z]
  intro j _ x _ hx
  unfold hit at hx
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ht
  unfold V
  linarith [T.D_start hα hL x,T.D_nonneg hα (j+1) x]

def deviation (t : ℝ) (x : Ω) : Prop :=
  ∃ k < n, T.ok k x ∧ t ≤ |T.M (k+1) x - T.M 0 x|

/-- Both signs of the deviation, up to and including the first step leaving
the allowed region. The exponent constant is 1 / (32 (C+1)). -/
theorem concentration {t : ℝ} (hL : 1 ≤ L) (hb : 0 < b) (hC : 0 ≤ C)
    (ht : 0 < t) (hu : t ≤ U) :
    T.p.prob (T.deviation t) ≤ 2 * exp (-(t^2 / (32*(C+1)*L*U*b))) := by
  have hU := ht.trans_le hu
  have hL' : 0 < L := by linarith
  have hcp : 0 < C+1 := by linarith
  let α := t / (2*L*U)
  let θ := α / (8*(C+1)*b)
  have hα : 0 < α := by unfold α; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have eα : α * (2*L*U) = t := div_mul_cancel₀ _ (by positivity)
  have eθ : θ * (8*(C+1)*b) = α := div_mul_cancel₀ _ (by positivity)
  have hl : α*L ≤ 1 := by
    apply le_of_mul_le_mul_right _ hU
    nlinarith
  have htb : θ*(2*b) ≤ 1 := by
    have hα' := (le_mul_of_one_le_right hα.le hL).trans hl
    have hh := mul_nonneg hC (mul_nonneg hθ.le hb.le)
    linarith
  have ha : 4*C*b*θ ≤ α := by nlinarith [mul_pos hθ hb,mul_nonneg hC (mul_pos hθ hb).le]
  have he : θ * (t/2) = t^2 / (32*(C+1)*L*U*b) := by
    unfold θ α
    field_simp
    ring
  have h (σ : ℝ) (hs : |σ| ≤ 1) :=
    T.one_side hs hα.le hl hb.le hθ.le htb ha hL'.le (show α*(L*U) ≤ t/2 by linarith)
  let A := Law.crossed T.ok (T.hit 1 t) n
  let B := Law.crossed T.ok (T.hit (-1) t) n
  have hu' (x : Ω) : T.deviation t x → A x ∨ B x := by
    rintro ⟨k,hk,ho,hd⟩
    rcases le_abs.mp hd with h | h
    · exact Or.inl ⟨k,hk,ho,by simpa [hit] using h⟩
    exact Or.inr ⟨k,hk,ho,by simpa [hit] using h⟩
  have hp : T.p.prob (T.deviation t) ≤ T.p.prob (fun x => A x ∨ B x) := by
    apply Law.mono
    intro x
    by_cases h : T.deviation t x
    · simp [h,hu' x h]
    simp only [ite_eq_right h]
    split <;> norm_num
  rw [two_mul,← he]
  exact hp.trans ((T.p.prob_union A B).trans (add_le_add (h 1 (by norm_num)) (h (-1) (by norm_num))))
end Transport
end LinearCycles
end
