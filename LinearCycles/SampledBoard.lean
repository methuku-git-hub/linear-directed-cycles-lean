module

public import LinearCycles.ArcDegrees
public import LinearCycles.WitnessScale

/-! The first draw and the row and column loss bounds imply all combinatorial hypotheses for concentration on the offer board. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade Sampling

variable {N : ℕ} (hd : p*B = degreeScale N) (hp : 0 < p*B)

include s hp in
theorem other_role (b : Bool) (x : Active R) :
    (fiber (start (R := R)) finish (!b) (port start finish b x)).Nonempty := by
  let v := port start finish b x
  have hv : v ∈ Z := occupied_center s (b := b) ⟨x,mem_fiber.mpr rfl⟩
  have hh := (s.node_count v hv (!b) false).1
  rw [← (role_count s (!b) v).2] at hh
  exact (card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hh))).mono
    (filter_subset _ _)

include s hp hd in
theorem sampled_board {L : Finset (Cell (Active R))} (hl : L ⊆ cells start finish)
    (ht : Wiring.LossAtMost start finish L (degreeScale N/1000)) :
    Board start finish must L (degreeScale N) := by
  have he := sample_degree s hp
  rw [hd] at he
  exact ⟨he,other_role s hp,hl,ht⟩

include s hp hd in
theorem degree_nat (b : Bool) (v : V) :
    (fiber (start (R := R)) finish b v).card ≤ 3*N^100 := by
  have he := (sample_degree s hp).upper b v
  rw [hd,degreeScale] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [he,show (0:ℝ) ≤ (N:ℝ)^100 by positivity]

include s hp hd in
theorem degree_root (v : V) :
    (fiber (start (R := R)) finish true v).card ≤ rootDegree N :=
  (degree_nat s hd hp true v).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))

end LinearCycles.Tests
end
