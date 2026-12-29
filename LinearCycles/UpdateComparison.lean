module

public import LinearCycles.MixedComparison

/-! Compare the preliminary weights on every outcome, assuming the two normalizers meet their moment bounds. -/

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

def multiplierAt (S : Scheme V) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (T : I → V → ℝ) (N : ℕ) (F : Proposals Ω → Key V → ℝ) (x : Proposals Ω)
    (a : V × V) (q : Item Ω) :=
  (S.keep D a q).relative D q P F x (D.mixing T N q.1 x)

def updated (S : Scheme V) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (T : I → V → ℝ) (N : ℕ) (F : Proposals Ω → Key V → ℝ) (x : Proposals Ω)
    (W : Item Ω → ℝ) (q : Item Ω) :=
  W q * (S.full D q).relative D q P F x (D.mixing T N q.1 x)

def Normalized (S : Scheme V) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (F : Proposals Ω → Key V → ℝ) (q : Item Ω) (a : V × V) (d : ℝ) :=
  2/3 ≤ (S.full D q).normalizer D q P F ∧ 2/3 ≤ (S.keep D a q).normalizer D q P F ∧
    (S.keep D a q).normalizer D q P F - (S.full D q).normalizer D q P F ≤
      (2/3)*(d * S.radius a)

theorem hard_zero (hh : (S.full D q).hard D q x) :
    S.updated D P T N F x W q = 0 := by
  rw [updated,Retained.relative,Retained.mixed_zero hh,zero_div,mul_zero]

theorem update_range (hw : 0 ≤ W q) (hm : 2/3 ≤ (S.full D q).normalizer D q P F)
    (T : I → V → ℝ) (N : ℕ) (x : Proposals Ω) :
    0 ≤ S.updated D P T N F x W q ∧ S.updated D P T N F x W q ≤ 3*W q := by
  obtain ⟨hl,hu⟩ := Retained.relative_range hm (D.mix_range T N q.1 x) x
  exact ⟨mul_nonneg hw hl,(mul_le_mul_of_nonneg_left hu hw).trans_eq (mul_comm _ _)⟩

theorem update_compare (hw : 0 ≤ W q) (hF : F x = shift B.signal B'.signal)
    (hd : B.spent ≤ B'.spent)
    (hm : S.Normalized D P F q a (B'.spent-B.spent)) (T : I → V → ℝ) (N : ℕ) :
    S.compare D B' (S.updated D P T N F x W) a q ≤
      S.compare D B W a q * S.multiplierAt D P T N F x a q := by
  obtain ⟨hf,hk,he⟩ := hm
  have hh := Retained.normalizer_ratio hf (mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg _)) he
  have hi : (∑ j ∈ (S.full D q).keys \ (S.keep D a q).keys, F x j) +
      S.logFactor D B' a q + (B'.spent-B.spent) * S.radius a = S.logFactor D B a q := by
    rw [hF,cancellation,logFactor,logFactor]
    ring
  have hu := Retained.relative_ratio keep_sites keep_keys (D.mix_range T N q.1 x)
    (by linarith only [hf]) (by linarith only [hk]) hh hi
  unfold compare updated multiplierAt factor
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hw

theorem Controlled.updated_shift (hc : S.Controlled N p c M)
    (hk : goal N/2 ≤ phase N p k) (hl : goal N/2 ≤ phase N p (k+1))
    (hr : D.Removed s t (served x H) f)
    (hF : F x = shift Z Z')
    (hm : ∀ q ∈ S.rows D a, S.Normalized D P F q a (M * theta N p (c*S.multiplier) k))
    (hu : ∀ q, t.item q ≤ S.updated D P T N F x s.item q)
    (hp : S.paid D (S.board N p c M k Z) s.item N p H) :
    S.score D (S.board N p c M (k+1) Z') t.item a - S.score D (S.board N p c M k Z) s.item a ≤
      S.proxy D (S.board N p c M k Z) s.item N p x (S.multiplierAt D P T N F x) Z' a := by
  have hd : (S.board N p c M (k+1) Z').spent - (S.board N p c M k Z).spent =
      M * theta N p (c*S.multiplier) k := by
    simp only [board,elapsed_step,mul_add,add_sub_cancel_left]
  have hn : (S.board N p c M k Z).spent ≤ (S.board N p c M (k+1) Z').spent :=
    sub_nonneg.mp (hd.symm ▸ mul_nonneg hc.2.2.1.le (hc.1.theta_nn k))
  refine hc.score_shift hk hl hr (fun q hq => Retained.relative_range (hm q hq).2.1
    (D.mix_range _ _ _ _) x) ?_ hp
  intro q hq
  have he := hm q hq
  rw [← hd] at he
  refine le_trans ?_ (update_compare (W := s.item) (s.nonneg _ _) hF hn he T N)
  exact mul_le_mul_of_nonneg_right (hu q) (S.factor_pos _ _ _ _).le

end Scheme

end LinearCycles.ListChoice
end
