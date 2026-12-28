module

public import LinearCycles.OfferLinks

/-! Each offer affects at most eighteen rows for each turn in its allowed set. The stopped sum forecast follows without any conditioning assumptions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
open Guards
variable {R : A → Type} [∀ z, Fintype (R z)] {d : ℝ}
variable [DecidableEq I] {k : ℝ} {N : ℕ} {x : Draw X A} {s : Turn V → Option A}
  {U : I → Finset (Turn V)} {hd : 0 < d}
variable (out : Turn V → Option A) (allow : I → Finset (Turn V)) (L : A → Type)
    (hk : 1 ≤ k) (hb : 1 ≤ d/k)

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem offer_single (hc : ∀ z, Fintype.card (R z) ≤ 18) (y : I → Bool) (i : I) (q : Turn V) :
    (∑ l : Sigma R, (offers out allow R hk hb).value (i,q,l) y) ≤
      if q ∈ allow i then 18 else 0 := by
  rw [Fintype.sum_sigma]
  by_cases hq : q ∈ allow i
  · rw [ite_eq_left hq]
    cases he : out q with
    | none => simp [offers,he]
    | some z =>
      rw [sum_eq_single z]
      · refine le_trans (sum_le_sum (fun l _ => show (offers out allow R hk hb).value
          (i,q,⟨z,l⟩) y ≤ 1 from ?_)) ?_
        · simp only [offers]
          split <;> [split; skip] <;> first | exact inv_le_one_of_one_le₀ hk | norm_num
        simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
        exact_mod_cast hc z
      · intro w _ hw
        simp [offers,he,Ne.symm hw]
      simp
  simp [offers,hq]

theorem offer_affected (hc : ∀ z, Fintype.card (R z) ≤ 18)
    (ha : ∀ i, (allow i).card ≤ 10^10) (y : I → Bool) (i : I) :
    (∑ l ∈ univ.filter (fun l => i ∈ (offers out allow R hk hb).coords l),
      (offers out allow R hk hb).value l y) ≤ 18*10^10 := by
  rw [Finset.sum_filter,Fintype.sum_prod_type,sum_eq_single i]
  · simp only [offers,mem_singleton,ite_true]
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun q _ => offer_single out allow hk hb hc y i q).trans ?_
    rw [← Finset.sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) (by norm_num)
  · intro i' _ hne
    simp [offers,Ne.symm hne]
  simp

theorem offer_partners (hc : ∀ z, Fintype.card (R z) ≤ 18)
    (ha : ∀ i, (allow i).card ≤ 10^10) (hn : 200 ≤ N) (order : ℕ → I) (n : ℕ) (y : I → Bool) :
    Stage.partners (offers out allow R hk hb) order n N y := by
  intro j _ t
  rw [← Law.sum]
  refine le_trans ?_ (show (18:ℝ)*10^10 ≤ (N:ℝ)^110 from ?_)
  · rw [← Law.mean_const (reveal (bids I hb) (past order (j+1))
      (Function.update y (order j) t)) (18*10^10)]
    exact Law.mono _ fun x => offer_affected out allow hk hb hc ha x (order j)
  have hN : (200:ℝ) ≤ N := by exact_mod_cast hn
  exact le_trans (by norm_num : (18:ℝ)*10^10 ≤ 200^6)
    ((pow_le_pow_left₀ (by norm_num) hN 6).trans (pow_le_pow_right₀ (by linarith) (by decide)))

end LinearCycles.Sampling
end
