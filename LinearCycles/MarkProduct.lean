module

public import LinearCycles.MaximalMarks

/-! A product expansion absorbs the entire sum over possible separated markings. No probability union bound over sets S is used. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {A B : Finset (I × V)} {a : I} {m : I × V} {v : V}
variable {Q : Slots I V} {U₀ T : Finset I} {S : Finset V}

theorem half_exp : exp (1/2) ≤ 2 := by
  have hh : exp ((1:ℝ)/2)^2 ≤ 3 := by
    rw [← exp_nat_mul]
    norm_num
    exact exp_one_lt_three.le
  nlinarith

theorem LastScale.bonus_exp {l k : ℕ} (h : LastScale r N)
    (hk : k ≤ (l+2)*windowSize r N) : exp (bonus N * (k:ℝ)) ≤ 2^(l+1) := by
  refine (exp_le_exp.mpr (show bonus N*(k:ℝ) ≤ ((l+1:ℕ):ℝ)*(1/2) from ?_)).trans ?_
  · refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
      (by unfold bonus; positivity : 0 ≤ bonus N)).trans ?_
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h.bonus_bound
      (by positivity : 0 ≤ (l:ℝ)+2),Nat.cast_nonneg (α := ℝ) l]
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le half_exp _

theorem marking_sum (C : Finset I) (hm : 0 < M) (hs : 8*(C.card:ℝ) ≤ M) :
    ∑ A ∈ C.powerset, (4/M)^A.card ≤ 2 := by
  have he : ∑ A ∈ C.powerset, (4/M)^A.card = (1+4/M)^C.card := by
    simpa only [prod_const] using (prod_one_add (f := fun _ => 4/M) C).symm
  rw [he]
  refine (pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp (4/M) : 1+4/M ≤ exp (4/M))
    C.card).trans ?_
  rw [← exp_nat_mul]
  refine (exp_le_exp.mpr ?_).trans half_exp
  rw [← mul_div_assoc,div_le_iff₀ hm]
  linarith only [hs]

theorem small_domain (hn : 200 ≤ N) (hf : 1 ≤ F₀)
    (hu : U₀.card ≤ N^2) (hs : S.card ≤ N^F₀) :
    8*((U₀ ×ˢ S).card:ℝ) ≤ markFactor N F₀ := by
  rw [card_product,Nat.cast_mul]
  have hh : (U₀.card:ℝ)*S.card ≤ (N:ℝ)^(2+F₀) := by
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul hu hs
  unfold markFactor
  linarith only [hh,power_pay (k := 2+F₀) (l := 5*F₀) hn (by omega),
    show 0 ≤ (N:ℝ)^(2+F₀) by positivity]

theorem Prices.small_set (W : Prices Q (spacing N) c₀) (hc : c₀ ≤ 2)
    (h : LastScale r N) (hu : Q.active ⊆ U₀) (hk : Q.bounded (spacing N) (windowSize r N))
    (ht : (T \ Q.active).card ≤ 2*windowSize r N) (S : Finset V) :
    W.value ∅ * exp (bonus N * ((visitsIn T Q.label S).card:ℝ)) ≤
      2 * ∑ A ∈ (U₀ ×ˢ S).powerset, 4^A.card * W.value A := by
  obtain ⟨A,ha,hv,hb⟩ := Q.cover_bound (by unfold spacing; omega) hu hk ht S
  refine (mul_le_mul (W.restore hc hv) (h.bonus_exp hb) (exp_pos _).le
    (mul_nonneg (by positivity) (W.nonneg _))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun B => 4^(B.card) * W.value B)
    (fun B _ => mul_nonneg (by positivity) (W.nonneg _)) (mem_powerset.mpr ha)) (by norm_num))
  rw [pow_succ,show (4:ℝ) = 2*2 by norm_num,mul_pow]
  ring

end LinearCycles.Guards
end
