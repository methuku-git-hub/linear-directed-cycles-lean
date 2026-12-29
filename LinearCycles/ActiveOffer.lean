module

public import LinearCycles.JointOffers

/-! The second product rule uses one source for each cell. A source contributes its entire load when its coin is true. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

namespace Ledger
variable (L : Ledger I T V N D₂) {i j : I} {q t : T} {k : T ⊕ V}
variable {r : ℝ} (hr : 1 ≤ r) {y : I → Bool} {S : Finset I}

def unit (i : I) : Finset I := {i}

def active (i : I) (k : T ⊕ V) (y : I → Bool) := if y i then L.weight i k else 0

theorem active_nn (i : I) (k : T ⊕ V) (y : I → Bool) : 0 ≤ L.active i k y :=
  by unfold active; split; exact L.weight_nn i k; exact le_rfl

theorem active_dep (i : I) (k : T ⊕ V) : Depends (unit i) (L.active i k) :=
  fun x y h => by rw [active,active,h i (mem_singleton_self _)]

theorem active_upper (i : I) (k : T ⊕ V) (y : I → Bool) :
    L.active i k y ≤ 10^10*contactCut N := by
  unfold active
  split
  · exact L.weight_le i k
  unfold contactCut; positivity

theorem active_floor (h : L.active i k y ≠ 0) : offerFloor N D₂ ≤ L.active i k y := by
  unfold active at h ⊢
  split at h
  next he => rw [ite_eq_left he]; exact L.weight_floor h
  contradiction

def products (hp : 0 < (N:ℝ)) (n : ℕ) : Rules I (fun _ : I => Bool) where
  Id := Fin (n+1) → I
  uses := footprint unit
  fee := productTest unit L.active n (offerFloor N D₂) (orderCap N)
  nn t y := product_nn unit (n := n) (y := fun i k => L.active i k y)
    (by unfold offerFloor cutoff; positivity : 0 < offerFloor N D₂)
    (by unfold orderCap; positivity : 0 < orderCap N)
    (fun i k => L.active_nn i k y) t

variable (hp : 0 < (N:ℝ))

theorem product_rank (n : ℕ) : (L.products hp n).rank (n+1) := by
  intro t
  exact (tuple_size unit (k := 1) (fun i => le_of_eq (card_singleton i))
    (show Fin (n+1) → I from t)).trans_eq (Nat.mul_one _)

theorem product_reads (n : ℕ) : (L.products hp n).reads id :=
  fun t => product_dep unit unit L.active L.active_dep _ _ t

variable [DecidableEq I]

theorem active_mean (i : I) (k : T ⊕ V) :
    (independent (coins I hr)).mean (L.active i k) = r⁻¹*L.weight i k := by
  rw [show L.active i k = (fun y => (fun b : Bool => if b then L.weight i k else 0) (y i))
    from rfl,coordinate_mean (coins I hr) i (fun b : Bool => if b then L.weight i k else 0)]
  simp [coins,coin,Law.mean]

end Ledger

end LinearCycles.Sampling
end
