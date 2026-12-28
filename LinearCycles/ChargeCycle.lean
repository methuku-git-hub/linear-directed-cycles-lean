module

public import LinearCycles.LightPaid

/-! At a fixed scale, a local walk law with small expected charges
suffices for the cycle conclusion. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

variable {F : ℕ} {D : Record.Decoder V} {τ B L p : ℝ}

theorem tour_order_bound (net : Network X r τ B Z W) (hn : 0 < Nat.card V)
    (hτ : τ ≤ 1/10^6) (hB : 0 < B) (hp : 0 < p) (hd : 10^6 ≤ p*B) :
    4 ≤ p * Nat.card V / 2 := by
  have h : 0 < (1-2*τ) * (Nat.card V : ℝ) := mul_pos (by linarith) (by positivity)
  obtain ⟨v,hv⟩ := nonempty_of_ne_empty (s := Z) (by
    intro hz
    have he := h.trans_le net.total.1
    simp [hz] at he)
  have he := (net.degrees v).1.trans ((single_le_sum
    (f := fun i => ∑ j ∈ Z, W i j) (fun i _ => sum_nonneg fun j _ => net.nonneg i j) hv).trans
      net.total.2)
  have hx : B/2 ≤ (Nat.card V : ℝ) := le_trans (by nlinarith) he
  linarith [mul_le_mul_of_nonneg_left hx hp.le]

variable [∀ e, Fintype (Ω e)] (P : ∀ e, Law (Ω e))
variable (C : Bool → ∀ e, Ω e → Prop)
  (y : (∀ e, Ω e) → Arc V → V)
  (s : (∀ e, Ω e) → Arc V → Arc V → Set V)

theorem charge_cycle (net : Network X r τ B Z W) (hc : Region.Counted X r B L Z W F D)
    (hn : 0 < Nat.card V) (hτ : τ ≤ 1/10^6) (hB : 0 < B) (hL : 10^18 ≤ L)
    (hp : 0 < p) (hd : L^3 ≤ p*B) (hv : ∀ v, ((around X (100*r) v).card : ℝ) ≤ exp L)
    (hw : LocalWalk y s X r) (hem : ∀ z e, s z e e = ∅)
    (hμ : Intensity P C Z W p) (hdist : ∀ e z, C false e z → ¬C true e z)
    (he : Cheap (extent X r) P (charge C y s X r Z W (p*B)) Z W p) :
    ∃ c : Cycle X, p * Nat.card V / 2 ≤ c.length := by
  obtain ⟨x,a,_,hl,hr⟩ := sample_network (extent X r) P C (charge C y s X r Z W (p*B))
    net hc hτ hB hL hp hd hv (extent_size _ _) (extent_short _ _)
    (charge_pos C y s (by positivity)) (charge_depends C y s hw _) hμ he hdist
  have hd' : 10^6 ≤ p*B := le_trans (by linarith [pow_le_pow_left₀ (by norm_num) hL 3]) hd
  exact paid_tour net hr hτ hB hp hd' (tour_order_bound net hn hτ hB hp hd')
    (light_paid C y s (by positivity) net.localArc hw hem kept_actual hl)

end LinearCycles.Tests
end
