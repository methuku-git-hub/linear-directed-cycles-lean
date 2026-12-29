module

public import LinearCycles.SampleWiring
public import LinearCycles.CleanExists

/-! Both roles of the first sample satisfy the degree hypotheses for the deletion process. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade

theorem occupied_center (s : Sampled Z W B p R) {v : V} {b : Bool}
    (h : (fiber (start (R := R)) finish b v).Nonempty) : v ∈ Z := by
  obtain ⟨x,hx⟩ := h
  rw [← mem_fiber.mp hx]
  cases b
  · exact active_finish s x
  exact active_start s x

theorem role_count (s : Sampled Z W B p R) (b : Bool) (v : V) :
    (fiber (start (R := R)) finish b v).card =
      countIn (R false) (node Z W v b) + countIn (R true) (node Z W v b) ∧
    ((fiber (start (R := R)) finish b v).filter must).card =
      countIn (R false) (node Z W v b) := by
  let H := fun i j => if b then i = v else j = v
  constructor
  · cases b <;> simpa [fiber,port,H,node,finish,start] using active_count s H
  cases b <;> simpa [fiber,port,H,node,finish,start,filter_filter] using must_count s H

theorem sample_degree (s : Sampled Z W B p R) (hp : 0 < p*B) :
    Degree (start (R := R)) finish must (p*B) := by
  refine ⟨hp,?_,?_⟩
  · intro b v he
    rw [(role_count s b v).2]
    exact (s.node_count v (occupied_center s he) b false).1
  intro b v
  by_cases he : (fiber (start (R := R)) finish b v).Nonempty
  · rw [(role_count s b v).1,Nat.cast_add]
    have hv := occupied_center s he
    linarith only [(s.node_count v hv b false).2,(s.node_count v hv b true).2]
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  linarith only [hp]

end LinearCycles.Tests
end
