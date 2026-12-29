module

public import LinearCycles.ActiveLists

/-! The testing budget scales with the number of marked places. Every occupied role has its own test with a controlled deletion threshold. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade Region
variable [Fintype V] {F r : ℕ} {X : Digraph V} {L τ : ℝ} {D : Record.Decoder V}
  (net : Network X r τ B Z W) (hτ : τ ≤ 1/10^6)
  (hB : 0 < B) (hL : 10^18 ≤ L) (hp : 0 < p)
variable (l : Test Z (admissible X r D L B Z W F))

def limits (X : Digraph V) (r F : ℕ) (D : Record.Decoder V) (L B p : ℝ)
    (Z : Finset V) (W : Kernel V) (l : Test Z (admissible X r D L B Z W F)) :=
  p * budget X r D L W l / 10^12

def testsOn (R : Bool → Finset (Arc V)) (X : Digraph V) (r F : ℕ) (D : Record.Decoder V)
    (L B : ℝ) (Z : Finset V) (W : Kernel V) (l : Test Z (admissible X r D L B Z W F)) :=
  listed R (mask X r D L W l)

theorem places_pos : 0 < (places l).card :=
  size_pos (fun _ ha => (mem_filter.mp ha).2.1.inhabited) l

include net hτ hB hL hp in
theorem limits_lower :
    p*B * (places l).card ≤ 10^24 * L * limits X r F D L B p Z W l := by
  have ht := mul_le_mul_of_nonneg_left (mass net hτ hB hL D l) hp.le
  unfold limits
  linarith only [ht]

include net hτ hB hL hp in
theorem limits_pos : 0 < limits X r F D L B p Z W l := by
  have hl : 0 < L := by linarith
  have ht := limits_lower net hτ hB hL hp l
  have hn := places_pos l
  exact pos_of_mul_pos_right ((show 0 < p*B * (places l).card by positivity).trans_le ht)
    (by positivity)

include s net hτ hB hL hp in
theorem list_cover (F : ℕ) (D : Record.Decoder V) :
    Covers (start (R := R)) finish (testsOn R X r F D L B Z W)
      (limits X r F D L B p Z W) (p*B) := by
  refine ⟨limits_pos net hτ hB hL hp,?_⟩
  intro b v he
  have hv := occupied_center s he
  refine ⟨(.inl ⟨v,hv⟩,b),fiber_list s,?_⟩
  change p * (∑ j ∈ Z, W v j) / 10^12 ≤ _
  have ht : (∑ j ∈ Z, W v j) ≤ 3*B/2 := by nlinarith [(net.degrees v).2]
  linarith only [mul_le_mul_of_nonneg_left ht hp.le]

end LinearCycles.Tests
end
