module

public import LinearCycles.Cube
public import LinearCycles.ShortGenerators
public import DirectedCycles.StabilizerRemovalGraph
public import DirectedCycles.FiniteTriplingStructure

/-!
Collapse both the commutators and the stabilizers in a single quotient.
The same action supplies invariance, the orbit count and a lift of every cycle.
-/

public section
open DirectedCycles
open scoped Classical Pointwise commutatorElement IsMulCommutative
namespace LinearCycles

/-- Cardinality loss when adjoining a normal subgroup. -/
private theorem join_bound {G : Type} [Group G] [Finite G] (A B : Subgroup G) [A.Normal] :
    Nat.card ↥(A ⊔ B : Subgroup G) ≤ Nat.card A * Nat.card B := by
  let f : A × B → ↥(A ⊔ B : Subgroup G) :=
    fun p => ⟨p.1.val * p.2.val, Subgroup.mul_mem _
      (show p.1.val ∈ A ⊔ B from (show A ≤ A ⊔ B from le_sup_left) p.1.property)
      (show p.2.val ∈ A ⊔ B from (show B ≤ A ⊔ B from le_sup_right) p.2.property)⟩
  have hs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ (A : Set G) * (B : Set G) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left A B
        (by rw [Subgroup.normalizer_eq_top]; exact le_top)]
      exact hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective f hs

def kernelCost (B r c t : ℕ) :=
  B ^ (∑ i ∈ Finset.range c, (∑ j ∈ Finset.range c, r ^ (j+1)) ^ (i+1)) *
    t.factorial ^ (c * ∑ i ∈ Finset.range c, r ^ (i+1))

theorem smallNormalKernel {G V : Type} [Group G] [Finite G] [MulAction G V]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (x : V)
    (ht : ∀ x y : V, ∃ g : G, g • x = y)
    (B r c I t : ℕ) (hst : Nat.card (MulAction.stabilizer G x) ≤ B)
    (hr : Group.rank N ≤ r) (hc : Group.nilpotencyClass N ≤ c) (hind : N.index ≤ I)
    (S : Set G) (h1 : 1 ∈ S) (hi : S⁻¹ = S) (hg : Subgroup.closure S = ⊤)
    (hsmall : Nat.card ↥(S ^ (6*(2*I+1)*t)) < t^3) :
    ∃ L : Subgroup G, L.Normal ∧ L ≤ N ∧ Nat.card L ≤ kernelCost B r c t ∧
      commutator N ≤ L.comap N.subtype ∧ ∀ y : V, N ⊓ MulAction.stabilizer G y ≤ L := by
  have hcomm := derived_of_small_ball N S h1 hi r c (2*I+1) t hr hc
    (shortGenerators N S h1 hi hg I hind) hsmall
  have he : (commutator N).map N.subtype = ⁅N,N⁆ := by
    rw [commutator, Subgroup.map_commutator, Subgroup.map_top, Subgroup.subtype_range]
  let L := stabilizerClosure N x ⊔ ⁅N,N⁆
  refine ⟨L, inferInstance, sup_le (stabilizerClosure_le N x) (Subgroup.commutator_le_left N N),
    ?_, ?_, fun y => (normal_stabilizer_le_closure N x ht y).trans le_sup_left⟩
  · refine (join_bound _ _).trans (Nat.mul_le_mul
      (stabilizerClosure_card_bound N x B r c hst hr hc) ?_)
    rw [← he, Subgroup.card_map_of_injective N.subtype_injective]
    exact hcomm
  · rw [← Subgroup.map_le_iff_le_comap, he]
    exact le_sup_right

/-- The quotient can be used even when the induced action of G has a kernel. -/
theorem abelianQuotient {G V : Type} [Group G] [Finite G] [Fintype V] [MulAction G V]
    (X : Digraph V) (hX : ∀ g : G, ∀ x y, X (g • x) (g • y) ↔ X x y)
    (x : V) (ht : ∀ u v : V, ∃ g : G, g • u = v) (hsc : StronglyConnected X)
    (N L : Subgroup G) [L.Normal] (hLN : L ≤ N)
    (hcomm : commutator N ≤ L.comap N.subtype)
    (hstab : ∀ y : V, N ⊓ MulAction.stabilizer G y ≤ L) :
    ∃ (A W : Type) (_ : CommGroup A) (_ : Finite A) (_ : Finite W)
      (_ : MulAction A W) (Y : Digraph W),
      (∀ g : A, ∀ u v, Y (g • u) (g • v) ↔ Y u v) ∧
      (∀ g : A, ∀ w : W, g • w = w → g = 1) ∧ StronglyConnected Y ∧
      Nat.card (Quotient (MulAction.orbitRel A W)) ≤ N.index ∧
      Nat.card V ≤ Nat.card W * Nat.card L ∧
      (∀ C : Cycle Y, ∃ D : Cycle X, C.length ≤ D.length) := by
  let : Fintype G := Fintype.ofFinite G
  let W := Quotient (MulAction.orbitRel L V)
  let A := N ⧸ L.comap N.subtype
  let : IsMulCommutative A :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm
  obtain ⟨act, hf, compat⟩ := exists_free_quotient_action N L hLN hstab
  let : MulAction A W := act
  refine ⟨A, W, inferInstance, inferInstance, inferInstance, act,
    QuotientDigraph X Quotient.mk'', free_quotient_graph_invariant X hX N L act compat, hf,
    quotient_stronglyConnected X Quotient.mk'' Quotient.mk''_surjective hsc, ?_, ?_,
    normal_orbit_cycle_lift X hX ht L⟩
  · rw [quotient_orbit_card_eq N L hLN act compat]
    exact orbit_count_le_index N x ht
  · let : Fintype W := Fintype.ofFinite W
    simpa only [Nat.card_eq_fintype_card] using
      (card_le_orbit_quotient_mul_group (L := L) (V := V))

end LinearCycles
