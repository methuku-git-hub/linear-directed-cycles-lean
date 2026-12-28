module

public import LinearCycles.Cover
public import LinearCycles.RecordCount
public import LinearCycles.FixedNetwork

/-! A uniform family of local tests for all cuts. The coefficient and
the number of tests are explicit, without asymptotic notation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}
open Kernel
variable {Z S P : Finset V} {W : Kernel V} {B : ℝ} {z : V → ℝ}
open Real

structure Counted (X : Digraph V) (r : ℕ) (B L : ℝ) (Z : Finset V) (W : Kernel V)
    (F : ℕ) (U : Record.Decoder V) : Prop where
  number : ∀ s v, ((records X r F s v).card : ℝ) ≤ exp (5*L*s)
  lists : ∀ S ⊆ Z, ∃ (J : Finset (Finset V)) (f : Finset V → Label V F),
    (∀ P ∈ J, Local X r (f P) ∧
      B * ((f P).atSet.card : ℝ) ≤ 10^12*L*portion (both X r U (10^9*L) Z (f P)) Z W ∧
      ∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → ∀ b : Prop,
        (side X r U (10^9*L) Z (f P) b i j ↔
          Near X (10*r) (f P).atSet i ∧ (i ∈ S ↔ b) ∧ (j ∈ S ↔ ¬b))) ∧
    (∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → ¬(i ∈ S ↔ j ∈ S) →
      ∃! P, P ∈ J ∧ both X r U (10^9*L) Z (f P) i j)

theorem pay_bound {D L k n : ℝ} (hb : 0 < B) (hd : B ≤ D) (hL : 1 ≤ L)
    (hk : 0 ≤ k) (hn : n ≤ (16*Record.rate L (D/20)+1000/B)*k) :
    B*n ≤ 10^12*L*k := by
  have hd' := hb.trans_le hd
  have he : B * (16 * Record.rate L (D/20)) ≤ 32*10^10*L := by
    unfold Record.rate
    field_simp
    nlinarith
  have hh : B*(16*Record.rate L (D/20)+1000/B) ≤ 10^12*L := by
    rw [mul_add,mul_div_cancel₀ _ hb.ne']
    linarith
  exact (mul_le_mul_of_nonneg_left hn hb.le).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hk)

end LinearCycles.Region
namespace LinearCycles.Kernel
open Real Finset Region DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

theorem counted (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) (hd : 0 < D)
    {r : ℕ} (hg : Span X r K) (e : V) (hr : ∀ v, 99/100 ≤ reverseMass K D R v)
    (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4)
    {L : ℝ} (hL : 36 ≤ L) (hD : 2*10^9*L ≤ D/20)
    (hvol : ((around X (100*r) e).card : ℝ) ≤ exp L)
    (hBD : B ≤ D) :
    Counted X r B L Z (arcWeight T Z e) (around X (3*r) e).card (decoder K D B R Z T e) := by
  have hsmall : ((around X (3*r) e).card : ℝ) ≤ exp L := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hvol
    exact fun _ hx => mem_around.mpr ((mem_around.mp hx).mono (by omega))
  refine ⟨count_exp ht e hL hvol,?_⟩
  intro S hS
  obtain ⟨f,hf,hh⟩ := cover ht c h hk hb hp hs hd hS hg e hr hvar (by linarith)
    hD hsmall
  refine ⟨parts X r (cutPoints K T Z B e S),f,?_,hh⟩
  intro P hP
  obtain ⟨hu,hc,he⟩ := hf P hP
  refine ⟨hu,pay_bound hb hBD (by linarith) ?_ hc,he⟩
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split
    · exact weight_nonnegative h (by linarith) e i j
    exact le_rfl

end LinearCycles.Kernel
end
