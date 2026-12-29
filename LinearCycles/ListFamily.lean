module

public import LinearCycles.ListScale
public import LinearCycles.FamilyJoin
public import LinearCycles.ResidualMean
public import LinearCycles.NetworkSample

/-! Degree and cut lists form one family at the scale of the arc sampling. Its size count, read locations and failure probabilities are explicit. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation Real
variable {p : ℝ} {J : Arc V → V → ℝ} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (M : Finset (Arc V)) (d : Bool) {T : ℝ} {k : ℕ}
variable (D : Rules (Arc V) (Outcome X A)) {x : Draw X A}
open Region
variable {r F : ℕ} {U : Record.Decoder V} {Z : Finset V} {W : Kernel V} {τ m ℓ : ℝ}
variable (h : ListScale k p m ℓ) (net : Network X r τ m Z W) (hs : τ ≤ 1/10^6)
  (hc : Counted X r m ℓ Z W F U) (hv : ∀ v, ((around X (100*r) v).card : ℝ) ≤ exp ℓ)
  (hd : D.reads zone) (hb : Short X r D.uses)
  (ha : Intensity (arcLaw X a) (color X) Z W p)
  (he : ∀ b, D.expected (sample P a) b ≤ activity p J b / 10^5)

def location : Coordinate V → V
  | .inl b => b.1
  | .inr q => q.1.1

omit [Fintype A] in
theorem scope_inside (l : Test Z (admissible X r U ℓ m Z W F))
    (hs : Short X r D.uses) (hg : Span X (6*r) W) :
    zone (scope (mask X r U ℓ W l) D.uses) ⊆ region X r location (places l) := by
  intro i hi
  have hu := (mem_zone _).mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  cases i with
  | inl b =>
    exact support_near D.uses hs hg l b (hu (mem_singleton_self b))
  | inr q =>
    exact support_near D.uses hs hg l q.1 (hu (by simp [requiredArcs,ends]))

def listTests (r F k : ℕ) (U : Record.Decoder V) (ℓ m : ℝ) (Z : Finset V) (W : Kernel V) :
    Law.Family V (Outcome X A) where
  Id := Test Z (admissible X r U ℓ m Z W F)
  size l := (places l).card
  centers := places
  bad l := listFails a (mask X r U ℓ W l) D k (p * Tests.budget X r U ℓ W l)

omit [Fintype A] in
theorem twice_mean :
    ∑ b ∈ M, activity p J b = 2 * meanCount X a M d := by
  simp only [activity,meanCount,expected,arcLaw_color,Finset.mul_sum,mul_assoc]

include he in
theorem raw_incidence (ht : 0 < T) (hμ : meanCount X a M false ≤ T) :
    ∑ b ∈ M, D.expected (sample P a) b ≤ T/10000 := by
  refine (sum_le_sum fun b _ => he b).trans ?_
  rw [← Finset.sum_div,twice_mean (X := X) a M false]
  linarith

include h net hs hc hv hd hb ha he in
theorem list_bounds :
    (listTests a D r F k U ℓ m Z W).Bounds (sample P a) X r location (6*ℓ) (8*ℓ) := by
  let Y := admissible X r U ℓ m Z W F
  have hLoc (l) (hl : l ∈ Y) := (mem_filter.mp hl).2.1
  have hp (l : Test Z Y) := size_pos (fun i hi => (hLoc i hi).inhabited) l
  have hL : 36 ≤ ℓ := by linarith [h.big]
  refine ⟨hp,fun _ => le_rfl,?_,index_count hL hv hLoc hc.number,?_⟩
  · intro l x y _ _ hi
    exact list_local a _ D hd _ _ x y (fun i h' =>
      hi i (scope_inside D l hb net.localArc h'))
  intro l
  have hm := list_mass h net hs l
  have ht := lt_of_lt_of_le (by have := h.rank; have := hp l; positivity) hm
  have hμ (d) : meanCount X a (mask X r U ℓ W l) d ≤ p * Tests.budget X r U ℓ W l :=
    (expected_sum (arcLaw X a) (color X) ha _ (mask_sub _ _ _ _ _ l) d).trans_le
      (mul_le_mul_of_nonneg_left (mask_sum net U ℓ l) h.rate.le)
  exact (list_tail P a _ D hd h.rank ht hμ (raw_incidence P a _ D he ht (hμ false))).trans
    (list_exponent h.rank (hp l) hm)

end LinearCycles.Sampling
end
