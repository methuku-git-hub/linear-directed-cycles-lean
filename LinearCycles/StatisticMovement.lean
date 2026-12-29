module

public import LinearCycles.SignalMovement

/-! The score statistic moves by at most eight times the tangent-weighted sensitivity, uniformly in every other proposal. -/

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

def maskedSum (S : Scheme V) (D : Lists I V Ω) (B : Board V) (W : Item Ω → ℝ)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (a : V × V) (x : Proposals Ω) :=
  ∑ q ∈ S.rows D a, S.maskedAt D B W P T N a q x

def errorAt (S : Scheme V) (D : Lists I V Ω) (B : Board V) (s : State I V Ω)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (p : ℝ) (a : V × V) :=
  S.statistic D P s T B N p (S.inputs D B s.item P) a

include ho ht hn hb

include hw in
theorem mask_jump (hu : ∀ q ∈ S.rows D a,
    2/3 ≤ (S.keep D a q).normalizer D q P (S.corrections D B W P)) :
    FromRest (S.maskedSum D B W P T N a) (fun i o => 3 * S.exposureSum D B W T N a i o) := by
  intro i x o
  dsimp only
  rw [maskedSum,maskedSum,← sum_sub_distrib,exposureSum,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun q hq => masked_jump ho ht hn hb hw (hu q hq) i x o)

theorem statistic_jump (ha : S.valid a) (hc : Clock N p)
    (hu : ∀ q ∈ S.rows D a, 2/3 ≤ (S.keep D a q).normalizer D q P (S.corrections D B s.item P)) :
    FromRest (S.errorAt D B s P T N p a) (fun i o => 8 * S.exposureSum D B s.item T N a i o) := by
  intro i x o
  let y := Function.update x i o
  let z := Function.update x i none
  have hs : ∀ q, 0 ≤ s.item q := fun _ => s.nonneg _ _
  have he : S.errorAt D B s P T N p a y - S.errorAt D B s P T N p a z =
      (S.maskedSum D B s.item P T N a y - S.maskedSum D B s.item P T N a z) / (1-pace N p)
        - (S.signalSum D B s.item P a y - S.signalSum D B s.item P a z) := by
    unfold errorAt statistic proxy
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_right,← sub_div,add_sub_add_right_eq_sub]
    rfl
  have hm := mask_jump ho ht hn hb hs hu i x o
  have hg := signal_jump ho ht hn hb hs ha P i x o
  have hd : 0 < 1-pace N p := by linarith only [hc.decay.1]
  have hh : 0 ≤ S.exposureSum D B s.item T N a i o := by
    exact sum_nonneg fun q _ => mul_nonneg (tangent_nn hb hs S D a q)
      ((movement_range ht hn S q i o).1.trans (movement_range ht hn S q i o).2)
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hd]
  have ht' : |S.maskedSum D B s.item P T N a y - S.maskedSum D B s.item P T N a z| /
      (1-pace N p) ≤ 6*S.exposureSum D B s.item T N a i o := by
    rw [div_le_iff₀ hd]
    refine hm.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc.decay.1 hh]
  dsimp only at hg ⊢
  unfold y z at ht' ⊢
  linarith only [ht',hg]

end Scheme

end LinearCycles.ListChoice
end
