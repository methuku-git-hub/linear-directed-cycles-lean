module

public import LinearCycles.Law

/-! Finite independent coordinates and conditional expectation after any disclosures. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

def independent : Law (∀ i, Ω i) where
  mass x := ∏ i, (P i).mass (x i)
  nonneg x := prod_nonneg (fun i _ => (P i).nonneg _)
  norm := by
    rw [← Fintype.prod_sum (fun i a => (P i).mass a)]
    simp [Law.norm]

def freeze (S : Finset ι) (x : ∀ i, Ω i) (i : ι) : Law (Ω i) :=
  if i ∈ S then point (x i) else P i

def reveal (S : Finset ι) (x : ∀ i, Ω i) := independent (freeze P S x)

def Agree (S : Finset ι) (x y : ∀ i, Ω i) : Prop := ∀ i ∈ S, x i = y i

variable (S : Finset ι) (x y : ∀ i, Ω i)

theorem reveal_support (h : (reveal P S x).mass y ≠ 0) : Agree S x y := by
  intro i hi
  by_contra hn
  exact h (prod_eq_zero (mem_univ i) (by simp [freeze,hi,point,hn]))

theorem reveal_mul_mass :
    (reveal P S x).mass y * ∏ i ∈ S, (P i).mass (x i) =
      if Agree S x y then (independent P).mass y else 0 := by
  split
  next h =>
    have e : (∏ i ∈ S, (P i).mass (x i)) =
        ∏ i, if i ∈ S then (P i).mass (x i) else 1 := by rw [prod_ite_mem,univ_inter]
    rw [e]
    simp only [reveal,independent,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp [freeze,hi,point,h i hi]
    simp [freeze,hi]
  next h =>
    have he : (reveal P S x).mass y = 0 := by
      by_contra hn
      exact h (reveal_support P S x y hn)
    rw [he,zero_mul]

theorem prefix_prob :
    (independent P).prob (Agree S x) = ∏ i ∈ S, (P i).mass (x i) := by
  rw [prob_sum]
  simp_rw [← reveal_mul_mass P S x]
  rw [← sum_mul,Law.norm,one_mul]

theorem reveal_conditioned (h : 0 < (independent P).prob (Agree S x)) :
    reveal P S x = (independent P).conditioned (Agree S x) h := by
  suffices he : (reveal P S x).mass = ((independent P).conditioned (Agree S x) h).mass by
    exact by generalize reveal P S x = p at *; generalize (independent P).conditioned _ h = q at *
             cases p; cases q; simp_all
  funext y
  simp only [conditioned]
  apply (eq_div_iff h.ne').2
  rw [prefix_prob,reveal_mul_mass]

@[simp] theorem reveal_empty : reveal P ∅ x = independent P := by
  exact congrArg independent (show freeze P ∅ x = P from funext fun i => by simp [freeze])

theorem reveal_all (f : (∀ i, Ω i) → ℝ) : (reveal P univ x).mean f = f x := by
  refine ((reveal P univ x).congr (g := fun _ => f x) ?_).trans (mean_const _ _)
  intro y hy
  exact congrArg f (funext fun i => (reveal_support P univ x y hy i (mem_univ i)).symm)

theorem next_mass (j : ι) (a : Ω j) :
    (reveal P (insert j S) (Function.update x j a)).mass y =
      if a = y j then ∏ i ∈ univ.erase j, (freeze P S x i).mass (y i) else 0 := by
  unfold reveal independent
  dsimp only
  rw [← mul_prod_erase _ _ (mem_univ j)]
  have e : (∏ i ∈ univ.erase j, (freeze P (insert j S) (Function.update x j a) i).mass (y i)) =
      ∏ i ∈ univ.erase j, (freeze P S x i).mass (y i) := by
    apply prod_congr rfl
    intro i hi
    have hn := (mem_erase.mp hi).1
    simp [freeze,hn]
  rw [e]
  simp [freeze,point,ite_mul]

theorem tower (j : ι) (hj : j ∉ S) (f : (∀ i, Ω i) → ℝ) :
    (P j).mean (fun a => (reveal P (insert j S) (Function.update x j a)).mean f) =
      (reveal P S x).mean f := by
  simp only [mean,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [next_mass P S x z j,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,
    ite_true,← mul_assoc]
  congr 1
  change _ = ∏ i, (freeze P S x i).mass (z i)
  rw [← mul_prod_erase _ _ (mem_univ j)]
  simp [freeze,hj]


def Depends (I : Finset ι) (f : (∀ i, Ω i) → ℝ) : Prop :=
  ∀ x y, Agree I x y → f x = f y

theorem reveal_known {I : Finset ι} {f : (∀ i, Ω i) → ℝ} (hf : Depends I f)
    (h : I ⊆ S) : (reveal P S x).mean f = f x := by
  refine ((reveal P S x).congr (g := fun _ => f x) ?_).trans (mean_const _ _)
  intro z hz
  exact (hf x z fun i hi => reveal_support P S x z hz i (h hi)).symm

/-- Comparing two product laws costs only the density ratios on the
undisclosed coordinates on which the observable depends. -/
theorem reveal_compare (Q : ∀ i, Law (Ω i)) {I : Finset ι} {f : (∀ i, Ω i) → ℝ}
    (hf : Depends I f) (hf0 : ∀ z, 0 ≤ f z) (ha : Agree (I ∩ S) x y)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hp : ∀ i ∈ I, ∀ a, (P i).mass a ≤ d i * (Q i).mass a) :
    (reveal P S x).mean f ≤ (∏ i ∈ I \ S, d i) * (reveal Q S y).mean f := by
  generalize he : I \ S = T
  induction T using Finset.induction_on generalizing x y S with
  | empty =>
    have h : I ⊆ S := sdiff_eq_empty_iff_subset.mp he
    rw [reveal_known P S x hf h,reveal_known Q S y hf h,prod_empty,one_mul]
    exact (hf x y (fun i hi => ha i (mem_inter.mpr ⟨hi, h hi⟩))).le
  | @insert j T hj ih =>
    have hj' : j ∈ I \ S := he.symm ▸ mem_insert_self j T
    obtain ⟨hjI,hjS⟩ := mem_sdiff.mp hj'
    have ht : I \ insert j S = T := by
      rw [show I \ insert j S = (I \ S).erase j by
        ext i; simp only [mem_sdiff,mem_insert,mem_erase]; tauto, he, erase_insert hj]
    rw [← tower P S x j hjS,← tower Q S y j hjS,prod_insert hj]
    rw [← scale]
    unfold mean
    apply Finset.sum_le_sum
    intro a _
    let x' := Function.update x j a
    let y' := Function.update y j a
    have ha' : Agree (I ∩ insert j S) x' y' := by
      intro i hi
      obtain ⟨hiI,hiS⟩ := mem_inter.mp hi
      by_cases e : i = j
      · subst i; simp [x',y']
      simp [x',y',e,ha i (mem_inter.mpr ⟨hiI,(mem_insert.mp hiS).resolve_left e⟩)]
    have hh := ih (insert j S) x' y' ha' ht
    exact (mul_le_mul (hp j hjI a) hh (ge_zero _ hf0)
      (mul_nonneg (hd j) ((Q j).nonneg a))).trans_eq (by
        change d j * (Q j).mass a * ((∏ i ∈ T, d i) * (reveal Q (insert j S) y').mean f) =
          (Q j).mass a * (d j * (∏ i ∈ T, d i) * (reveal Q (insert j S) y').mean f)
        ring)

theorem reveal_congr {I : Finset ι} {f : (∀ i, Ω i) → ℝ}
    (hf : Depends I f) (hf0 : ∀ z, 0 ≤ f z) (ha : Agree (I ∩ S) x y) :
    (reveal P S x).mean f = (reveal P S y).mean f := by
  have aux (u v : ∀ i, Ω i) (h : Agree (I ∩ S) u v) :
      (reveal P S u).mean f ≤ (reveal P S v).mean f := by
    simpa using reveal_compare P S u v P hf hf0 h (fun _ => 1) (by simp) (by simp)
  exact le_antisymm (aux _ _ ha) (aux _ _ fun i hi => (ha i hi).symm)

theorem irrelevant {I : Finset ι} {f : (∀ i, Ω i) → ℝ}
    (hf : Depends I f) (hf0 : ∀ z, 0 ≤ f z) (j : ι) (hj : j ∉ S) (hn : j ∉ I)
    (a : Ω j) :
    (reveal P (insert j S) (Function.update x j a)).mean f = (reveal P S x).mean f := by
  rw [← tower P S x j hj, ← (P j).mean_const ((reveal P (insert j S) _).mean f)]
  apply Law.congr
  intro b _
  apply reveal_congr P _ _ _ hf hf0
  intro i hi
  have e : i ≠ j := fun he => hn (he ▸ (mem_inter.mp hi).1)
  simp [e]

end LinearCycles.Law
end
