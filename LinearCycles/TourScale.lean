module

public import LinearCycles.BalanceInput

/-! Numerical thresholds for the fixed-scale tour. These deliberately
leave room for the losses when rounding real targets to integers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
open Allocation
variable {W : Kernel V} {B p τ : ℝ} {R : Bool → Finset (Arc V)}
  (s : Sampled Z W B p R)

def thresholdT (d : ℝ) := ⌊d/2⌋₊
def thresholdM (d : ℝ) := ⌊3*d⌋₊
def thresholdB (d : ℝ) := ⌊d/1000⌋₊
def thresholdK (d : ℝ) := ⌊d/10^6⌋₊

theorem numeric {d : ℝ} (hd : 10^6 ≤ d) :
    4 ≤ thresholdT d ∧ 160*thresholdB d ≤ thresholdT d ∧
      1600*thresholdM d*thresholdK d ≤ (thresholdT d)^2 ∧
      ((thresholdT d + 1 : ℕ) : ℝ) ≤ 9/10*d ∧ 22/10*d ≤ (thresholdM d : ℝ) := by
  have h₀ : 0 ≤ d := by linarith
  have ht : d/3 ≤ (thresholdT d : ℝ) := by
    unfold thresholdT; linarith [Nat.lt_floor_add_one (d/2)]
  have h₁ : (4:ℝ) ≤ thresholdT d := by linarith
  have h₂ : (160:ℝ)*thresholdB d ≤ thresholdT d := by
    unfold thresholdB; linarith [Nat.floor_le (by positivity : 0 ≤ d/1000)]
  have h₃ : (1600:ℝ)*thresholdM d*thresholdK d ≤ (thresholdT d : ℝ)^2 := by
    have hm : (thresholdM d : ℝ) ≤ 3*d := Nat.floor_le (by positivity)
    have hk : (thresholdK d : ℝ) ≤ d/10^6 := Nat.floor_le (by positivity)
    refine le_trans (b := 1600*(3*d)*(d/10^6)) ?_ ?_
    · gcongr
    nlinarith [pow_le_pow_left₀ (by positivity) ht 2]
  refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,?_,?_⟩
  · unfold thresholdT
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ d/2)]
  unfold thresholdM
  linarith [Nat.lt_floor_add_one (3*d)]

include s in
theorem cycle_at_scale (net : Network X r τ B Z W)
    (hτ : τ ≤ 1/10^6) (hb : 0 < B) (hp : 0 < p)
    (hd : 10^6 ≤ p*B) (hn : 4 ≤ p * Nat.card V / 2)
    (point : Active R → V) (sites : Active R → Active R → Set V)
    (A : Finset (Tour.Cell (Active R)))
    (hr : ∀ i, ((Tour.row A i).card : ℝ) ≤ p*B/1000)
    (hv : ∀ i, ((Tour.col A i).card : ℝ) ≤ p*B/1000)
    (hw : ∀ q ∈ Tour.cells (start (R := R)) finish, q ∉ A → q.1 ≠ q.2 ∧
      ∃ l, Piece X (sites q.1 q.2) (point q.1) (point q.2) l)
    (hk : ∀ q ∈ Tour.cells (start (R := R)) finish, q ∉ A →
      ((Tour.overlaps start finish sites q).card : ℝ) ≤ p*B/10^6) :
    ∃ C : Cycle X, p * Nat.card V / 2 ≤ C.length := by
  have he := many_mandatory s net hτ hp hb
  have hE : 4 ≤ (univ.filter (must (R := R))).card := by
    rw [mandatory_card]
    exact_mod_cast hn.trans he
  obtain ⟨ht,hb',hk',h₀,h₁⟩ := numeric hd
  have hj (i : Active R) :
      thresholdT (p*B)+1 ≤ (univ.filter fun j : Active R => start j = start i ∧ must j).card ∧
      (Tour.exits (start (R := R)) (start i)).card ≤ thresholdM (p*B) := by
    have h₃ := enough s (active_start s i)
    exact ⟨Nat.cast_le.mp (h₀.trans h₃.1),Nat.cast_le.mp (h₃.2.trans h₁)⟩
  obtain ⟨C,hC⟩ := Tour.two_color start finish must X point sites hE
    (mandatory_cross s net hb hp) (balance_input s) A _ _ _ _ ht hj
    (fun i => Nat.le_floor (hr i)) (fun i => Nat.le_floor (hv i)) hb' hk' hw
    (fun q hq ha => Nat.le_floor (hk q hq ha))
  rw [mandatory_card] at hC
  exact ⟨C,he.trans (Nat.cast_le.mpr hC)⟩

end LinearCycles.Tests
end
