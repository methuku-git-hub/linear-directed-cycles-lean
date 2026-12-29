module

public import LinearCycles.ArcDegrees
public import LinearCycles.BalanceInput

/-! All active arcs together number at most three times the sampling rate times the order of the ambient digraph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade

include s in
theorem total_active (hp : 0 < p*B) :
    (Fintype.card (Active R):ℝ) ≤ 22/10 * (p*B) * Z.card := by
  have hh := sum_fiberwise_of_maps_to (s := univ) (t := Z)
    (g := start) (fun i _ => active_start s i) (fun _ => (1:ℝ))
  have he : (∑ v ∈ Z, ((fiber (start (R := R)) finish true v).card:ℝ)) =
      Fintype.card (Active R) := by simpa [fiber,port] using hh
  rw [← he,mul_comm _ (Z.card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun v _ => (sample_degree s hp).upper true v

include s in
theorem active_upper [Fintype V] {X : Digraph V} {r : ℕ} {τ : ℝ}
    (net : Network X r τ B Z W) (hτ : τ ≤ 1/10^6) (hb : 0 < B) (hp : 0 < p) :
    (Fintype.card (Active R):ℝ) ≤ 3 * p * Nat.card V := by
  have hh : ∑ _ ∈ Z, 4/5*B ≤ (Nat.card V:ℝ) :=
    (sum_le_sum (fun v _ => le_trans (by nlinarith) (net.degrees v).1)).trans net.total.2
  rw [sum_const,nsmul_eq_mul] at hh
  refine (total_active s (mul_pos hp hb)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh hp.le, show 0 ≤ p*B*Z.card by positivity]

end LinearCycles.Tests
end
