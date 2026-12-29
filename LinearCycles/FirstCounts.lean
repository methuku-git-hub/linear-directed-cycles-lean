module

public import LinearCycles.ListLimits
public import LinearCycles.FurtherDeletion

/-! The first draw controls the number of surviving roots in each test. List compliance makes the projected deletion admissible. -/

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

include net hp in
theorem list_upper (hc : ∀ d, Checked X r F L B p Z W D (indicator (R d))) :
    ((testsOn R X r F D L B Z W l).card:ℝ) ≤ 3*10^12*limits X r F D L B p Z W l := by
  let M := mask X r D L W l
  have hh := mul_le_mul_of_nonneg_left (mask_sum net D L l) hp.le
  have hu (d) : (countIn (R d) M:ℝ) ≤ 3/2 * (p*budget X r D L W l) := by
    have he := hc d l
    rw [count_sum] at he
    unfold M
    linarith only [(abs_le.mp he).2,hh,(abs_nonneg _).trans he]
  have ht := Nat.cast_le (α := ℝ) |>.mpr (listed_count R M)
  rw [Nat.cast_add] at ht
  change ((listed R M).card:ℝ) ≤ _
  unfold limits
  linarith only [hu false,hu true,ht]

theorem under_removal {S : Finset (Active R)}
    (hs : Under (testsOn R X r F D L B Z W) (limits X r F D L B p Z W) S) :
    Sampling.smallRemoval X r F D L B p Z W (dropSet S) := by
  intro l
  rw [drop_count]
  have hh := hs l
  unfold testsOn limits at hh
  have divs (x y : ℝ) (hx : 0 ≤ x) (h : x < y/10^12) : x ≤ y/1000 := by linarith
  apply divs _ _ (Nat.cast_nonneg _)
  exact lt_of_eq_of_lt (by congr 2; ext; simp only [mem_inter]) hh

end LinearCycles.Tests
end
