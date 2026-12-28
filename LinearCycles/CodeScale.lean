module

public import LinearCycles.CutInput

/-! Scaling the sparse code with the logarithmic neighborhood size. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]

theorem tail_small {L : ℝ} (hL : 16 ≤ L) {m : ℝ} (hm : m ≤ exp L) :
    m * tail (10^9*L) ≤ 1/4 := by
  have h : 0 < L := by linarith
  have he : -(((10^9*L)/100)^2 / (4*(52*(10^9*L)+13*(10^9*L/100)))) ≤ -(2*L) := by
    rw [neg_le_neg_iff,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg L]
  have h₁ : 16 ≤ exp L := by linarith [add_one_le_exp L]
  have h₂ : exp L * exp (-(2*L)) = (exp L)⁻¹ := by
    rw [← exp_add,show L + -(2*L) = -L by ring,exp_neg]
  refine le_trans (mul_le_mul_of_nonneg_right hm (by unfold tail; positivity)) ?_
  unfold tail
  calc
    _ ≤ exp L * (4 * exp (-(2*L))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
          (by norm_num)) (exp_pos _).le
    _ = 4 / exp L := by rw [mul_left_comm,h₂,div_eq_mul_inv]
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

def rate (L H : ℝ) := 10^9 * L / H

theorem local_code {D : Decoder V} {m : V → Minority V} {P : Finset V} {E : V → Prop}
    {z : V → ℝ} {H L : ℝ} {X : DirectedCycles.Digraph V} {r : ℕ}
    (h : Input D m z H (around X r) P E)
    (ht : DirectedCycles.VertexTransitive X) (e : V) (hL : 16 ≤ L)
    (hH : 2*10^9*L ≤ H) (hB : ((around X (3*r) e).card : ℝ) ≤ exp L) :
    ∃ C : Code V (around X (3*r) e).card, Describes D z P (10^9*L) C ∧
      (∀ a ∈ sites C, E a) ∧ (∀ a l d j, C a = some (l,d,some j) → 0 < D.f a j) ∧
      ((sites C).card : ℝ) ≤ 4*rate L H*∑ a, if E a then (m a).b else 0 := by
  let F := (around X (3*r) e).card
  let I := around X r
  let N := around X (2*r)
  have hF : 0 < F := card_pos.mpr ⟨e,mem_around.mpr (.refl _ _)⟩
  have hc (v) (k : ℕ) (hk : k ≤ 3*r) : (around X k v).card ≤ F := by
    rw [show (around X k v).card = (around X k e).card from
      ball_rows (underlying_vt ht) k v e]
    exact card_le_card fun a ha => mem_around.mpr ((mem_around.mp ha).mono hk)
  have hn (i j : V) (_ : j ≠ i) (hj : j ∉ N i) : Disjoint (I i) (I j) := by
    apply disjoint_left.mpr
    intro a hi ha
    apply hj
    exact mem_around.mpr (by rw [two_mul]; exact
      (mem_around.mp hi).trans (reverse_underlying (mem_around.mp ha)))
  have hm (a i : V) (hi : i ∉ N a) : a ∉ I i := by
    intro ha
    exact hi (mem_around.mpr ((reverse_underlying (mem_around.mp ha)).mono (by omega)))
  have ht₀ : 0 < rate L H := by
    have : 0 < H := by linarith
    have : 0 < L := by linarith
    unfold rate; positivity
  have hH₀ : 0 < H := by linarith
  have ht₁ : rate L H ≤ 1/2 := by
    unfold rate
    rw [div_le_iff₀ hH₀]
    linarith
  have he : rate L H * H = 10^9*L := div_mul_cancel₀ _ hH₀.ne'
  have h₂ (i : V) : (N i).card * tail (rate L H * H) ≤ 1/4 := by
    rw [he]
    exact tail_small hL ((Nat.cast_le.mpr (hc i (2*r) (by omega))).trans hB)
  have h₁ : tail (rate L H * H) ≤ 1/4 := by
    rw [he]
    simpa using tail_small hL (one_le_exp (by linarith : 0 ≤ L))
  have hh := sample_code h hF (fun v => hc v r (by omega)) (by linarith)
    N N hn hm ht₀ ht₁ h₁ h₂ h₂
  rwa [he] at hh

end LinearCycles.Record
end
