module

public import LinearCycles.MultiplierMovement

/-! Include the activation of the list's own family in its sensitivity. This controls the inactive contribution to the statistic for each test. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {x' : Proposals Ω}
variable {o : Option (Ω i)}

variable (ho : S.Ordered) (hk : R.keys ⊆ (S.full D q).keys)
    (hm : 2/3 ≤ R.normalizer D q P (S.corrections D B W P))
variable [Fintype V] (ht : D.Pins T N) (hn : 0 < (N:ℝ))
    (hb : B.Admissible) (hw : ∀ q, 0 ≤ W q)

def maskedAt (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (a : V × V) (q : Item Ω) (x : Proposals Ω) :=
  S.inactive D B W x (S.multiplierAt D P T N (S.corrections D B W P) x) a q

include ht hn

omit [∀ i, Fintype (Ω i)] in
theorem movement_range (S : Scheme V) (q : Item Ω) (i : I) (o : Option (Ω i)) :
    0 ≤ S.movement D T N q i o ∧ S.movement D T N q i o ≤ S.sensitivity D T N q i o := by
  have hh : 0 ≤ D.weakPay T q.1 i o / allowance N :=
    div_nonneg (ht.bill_nn _ _ _ _) (by unfold allowance; positivity)
  constructor
  · exact add_nonneg (by unfold Law.flag; split <;> norm_num) hh
  exact le_add_of_nonneg_right (by split <;> norm_num)

omit [∀ i, Fintype (Ω i)] in
theorem flag_le (S : Scheme V) (q : Item Ω) (i : I) (o : Option (Ω i)) :
    Law.flag (S.relevant D q i) o ≤ S.sensitivity D T N q i o :=
  le_trans (le_add_of_nonneg_right (div_nonneg (ht.bill_nn q.1 (D.weakHit q.1) i o)
    (by unfold allowance; positivity))) (movement_range ht hn S q i o).2

include ho hb hw

theorem masked_jump
    (hu : 2/3 ≤ (S.keep D a q).normalizer D q P (S.corrections D B W P)) :
    FromRest (S.maskedAt D B W P T N a q)
      (fun i o => 3 * (S.tangent D B W a q * S.sensitivity D T N q i o)) := by
  intro i x o
  have he := movement_range ht hn S q i o
  have hc := he.1.trans he.2
  have hy := tangent_nn hb hw S D a q
  have hp := mixed_jump ho keep_keys hu ht hn i x o
  dsimp only at hp ⊢
  unfold maskedAt inactive multiplierAt
  by_cases hi : q.1 = i
  · subst i
    rw [Function.update_self,Function.update_self,ite_eq_left rfl]
    by_cases ha : o = none
    · subst o
      rw [ite_eq_left rfl,sub_self,abs_zero]
      positivity
    have hs : 1 ≤ S.sensitivity D T N q q.1 o := by
      rw [sensitivity,ite_eq_left (And.intro rfl ha)]
      exact le_add_of_nonneg_left he.1
    obtain ⟨hl,hr⟩ := Retained.relative_range hu (D.mix_range T N q.1 (Function.update x q.1 none))
      (Function.update x q.1 none)
    rw [ite_eq_right ha,zero_sub,abs_neg,abs_mul,abs_of_nonneg hy,abs_of_nonneg hl]
    linarith only [mul_le_mul_of_nonneg_left hs hy,mul_le_mul_of_nonneg_left hr hy]
  rw [Function.update_of_ne hi,Function.update_of_ne hi]
  split
  · rw [← mul_sub,abs_mul,abs_of_nonneg hy]
    linarith only [mul_le_mul_of_nonneg_left hp hy,mul_le_mul_of_nonneg_left he.2 hy]
  rw [sub_self,abs_zero]
  positivity

end Scheme

end LinearCycles.ListChoice
end
