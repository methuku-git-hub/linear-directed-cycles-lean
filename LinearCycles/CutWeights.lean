module

public import LinearCycles.Law

/-! Number candidate cuts from 0 through L. The score is tilted
linearly and compared to its minimum over the remaining positions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

def suffixMin (U : ℕ → ℝ) (L i : ℕ) : ℝ :=
  if h : i ≤ L then (Icc i L).inf' ⟨i,mem_Icc.mpr ⟨le_rfl,h⟩⟩ U else U i

def weight (U : ℕ → ℝ) (L : ℕ) (d : ℝ) (i : ℕ) :=
  exp ((suffixMin U L i - U i)/d)

def tilt (F : ℕ → ℝ) (c : ℝ) (i : ℕ) := F i + c*i

theorem suffix_le (U : ℕ → ℝ) (L i : ℕ) : suffixMin U L i ≤ U i := by
  rw [suffixMin]
  split
  next h => exact inf'_le _ (mem_Icc.mpr ⟨le_rfl,h⟩)
  exact le_rfl

theorem suffix_last (U : ℕ → ℝ) (L : ℕ) : suffixMin U L L = U L := by
  simp [suffixMin]

theorem suffix_mono (U : ℕ → ℝ) (h : i ≤ j) (hj : j ≤ L) :
    suffixMin U L i ≤ suffixMin U L j := by
  rw [suffixMin,dite_eq_left (h.trans hj),suffixMin,dite_eq_left hj]
  refine le_inf' _ _ (fun k hk => inf'_le _ ?_)
  exact mem_Icc.mpr ⟨h.trans (mem_Icc.mp hk).1,(mem_Icc.mp hk).2⟩

theorem suffix_jump (hi : i < L) (h : suffixMin U L i < suffixMin U L (i+1)) :
    suffixMin U L i = U i := by
  rw [suffixMin,dite_eq_left hi.le] at h ⊢
  obtain ⟨k,hk,he⟩ := exists_mem_eq_inf' (show (Icc i L).Nonempty from ⟨i,mem_Icc.mpr ⟨le_rfl,hi.le⟩⟩) U
  have he' : k = i := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hk
    by_contra hn
    rw [he,suffixMin,dite_eq_left (show i+1 ≤ L from hi)] at h
    exact (not_le.mpr h) (inf'_le _ (mem_Icc.mpr ⟨by omega,hb⟩))
  rw [he,he']

theorem weight_pos (U : ℕ → ℝ) (L : ℕ) (d : ℝ) (i : ℕ) : 0 < weight U L d i := exp_pos _

theorem weight_le (U : ℕ → ℝ) (L i : ℕ) (hd : 0 < d) : weight U L d i ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (suffix_le _ _ _)) hd.le)

theorem jump_paid (hi : i < L) (h : U (i+1)-U i ≤ R) (hR : 0 ≤ R) (d : ℝ) :
    suffixMin U L (i+1)-suffixMin U L i ≤ R*weight U L d i := by
  rcases (suffix_mono U (Nat.le_succ i) hi).eq_or_lt with he|he
  · rw [he,sub_self]; exact mul_nonneg hR (weight_pos _ _ _ _).le
  rw [weight,suffix_jump hi he,sub_self,zero_div,exp_zero,mul_one]
  linarith [suffix_le U L (i+1)]

theorem weight_shift (h : i ≤ j) (hj : j ≤ L) (hd : 0 < d) :
    weight U L d i * (U i - U j) ≤ d * (weight U L d j - weight U L d i) := by
  let a := (suffixMin U L i-U i)/d
  let b := (suffixMin U L j-U j)/d
  have he : exp a * ((b-a)+1) ≤ exp b := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le).trans_eq ?_
    rw [← exp_add,add_sub_cancel]
  have hm : U i - U j ≤ d*(b-a) := by
    unfold b a
    rw [mul_sub,mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne']
    linarith [suffix_mono U h hj]
  change exp a * _ ≤ d * (exp b - exp a)
  linarith [mul_le_mul_of_nonneg_left hm (exp_pos a).le,mul_le_mul_of_nonneg_left he hd.le]

end LinearCycles.Cuts
end
