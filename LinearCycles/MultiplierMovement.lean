module

public import LinearCycles.InterpolationRate

/-! Uniform one-coordinate movement bounds for the strong and interpolated multipliers, using the original normalizer throughout. -/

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

def movement (S : Scheme V) (D : Lists I V Ω) (T : I → V → ℝ) (N : ℕ)
    (q : Item Ω) (i : I) (o : Option (Ω i)) :=
  Law.flag (S.relevant D q i) o + D.weakPay T q.1 i o / allowance N

def sensitivity (S : Scheme V) (D : Lists I V Ω) (T : I → V → ℝ) (N : ℕ)
    (q : Item Ω) (i : I) (o : Option (Ω i)) :=
  S.movement D T N q i o + if i = q.1 ∧ o ≠ none then 1 else 0

include ho hk hm

theorem hard_jump : FromRest (R.hardRate D q P (S.corrections D B W P))
    (fun i o => 3 * Law.flag (S.closeOffer D q i) o) := by
  intro i x o
  dsimp only
  by_cases hu : S.closeOffer D q i o
  · rw [Law.flag,ite_eq_left hu,mul_one,abs_le]
    constructor <;> linarith only [Retained.rates hm (Function.update x i o),
      Retained.rates hm (Function.update x i none)]
  unfold Retained.hardRate
  rw [ho.no_hard_change hk hu,sub_self,abs_zero,Law.flag,ite_eq_right hu,mul_zero]

theorem mixed_jump [Fintype V] (ht : D.Pins T N) (hn : 0 < (N:ℝ)) :
    FromRest (fun x => R.relative D q P (S.corrections D B W P) x (D.mixing T N q.1 x))
      (fun i o => 3 * S.movement D T N q i o) := by
  intro i x o
  dsimp only
  have hh (x : Proposals Ω) := Retained.relative_range hm (D.mix_range T N q.1 x) x
  have hd : 0 ≤ D.weakPay T q.1 i o / allowance N :=
    div_nonneg (ht.bill_nn _ _ _ _) (by unfold allowance; positivity)
  by_cases hu : S.relevant D q i o
  · rw [movement,Law.flag,ite_eq_left hu,abs_le]
    constructor <;> linarith only [hd,hh (Function.update x i o),hh (Function.update x i none)]
  have hc : ¬ S.closeOffer D q i o := fun h => hu (.inl h)
  have he : R.baseRate D q P (S.corrections D B W P) (Function.update x i o) =
      R.baseRate D q P (S.corrections D B W P) (Function.update x i none) := by
    unfold Retained.baseRate
    rw [ho.no_change hk hu]
  have hf : R.hardRate D q P (S.corrections D B W P) (Function.update x i o) =
      R.hardRate D q P (S.corrections D B W P) (Function.update x i none) := by
    unfold Retained.hardRate
    rw [ho.no_hard_change hk hc]
  obtain ⟨ha,hb,hc⟩ := Retained.rates hm (Function.update x i none)
  rw [Retained.interpolation,Retained.interpolation,he,hf,add_sub_add_left_eq_sub,
    ← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb),movement,Law.flag,ite_eq_right hu,zero_add,
    mul_comm (3:ℝ)]
  exact mul_le_mul (mixing_change ht hn _ i x o) (by linarith only [ha,hc])
    (sub_nonneg.mpr hb) hd

end Scheme

end LinearCycles.ListChoice
end
