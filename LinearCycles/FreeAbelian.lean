module

public import DirectedCycles.AbelianCayleyCycle
public import DirectedCycles.AbelianNormalClosure
public import DirectedCycles.NilpotentUniformBounds
public import DirectedCycles.ReturnLiftDensity
public import DirectedCycles.SemiregularContraction
public import DirectedCycles.SemiregularOrbitCycles
public import DirectedCycles.SemiregularReturnLifting
public import DirectedCycles.SubsingletonLayers

/-!
A linear bound for a free abelian action with boundedly many orbits.
All return walks and contractions are supplied by the earlier development.
We use the actual length of the auxiliary cycle in the abelian case.
No bound on the degree or on the rank of the abelian group is needed.
-/

public section

open DirectedCycles
namespace LinearCycles

private theorem closure_card {G : Type*} [CommGroup G] [Finite G] (a : G) :
    Nat.card (elementClosure a) = orderOf (QuotientGroup.mk' (elementCommutators a) a) := by
  have hi : Function.Injective (QuotientGroup.mk' (elementCommutators a)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [QuotientGroup.ker_mk', abelian_elementCommutators]
  rw [orderOf_injective _ hi, abelian_elementClosure, Nat.card_zpowers]

private theorem largeReturn {G V : Type*} [CommGroup G] [Finite G] [Finite V] [MulAction G V]
    (X : Digraph V) (hX : ∀ g : G, ∀ x y, X (g • x) (g • y) ↔ X x y)
    (hfree : ∀ g : G, ∀ x : V, g • x = x → g = 1) (hsc : StronglyConnected X)
    (a : G) (W : ActionOrbitCycleWalk G X a) (hK : elementClosure a ≠ ⊤)
    (hh : 24 * (Nat.card (Quotient (MulAction.orbitRel G V)) + 1) <
      orderOf (QuotientGroup.mk' (elementCommutators a) a)) :
    ∃ L : Cycle X, Nat.card G ≤ 16 * L.length := by
  let K := elementClosure a
  let : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hK
  obtain ⟨S, _, hconn, extend⟩ := semiregular_return_lifting X hX hfree hsc a W
    (Group.rank G) 1 1 le_rfl CommGroup.nilpotencyClass_le_one le_rfl (by omega)
  obtain ⟨C, hC, _⟩ := abelian_cayley_cycle _ (cayley_stronglyConnected_generates _ hconn)
  obtain ⟨R⟩ := extend C
  let U := cyclicAuxiliaryGroup a (1+1) (cycleRunData R.runs R.labels) R.nonempty
  have hbot : U = ⊥ := le_bot_iff.mp (R.group_le.trans (abelian_elementCommutators a).le)
  let : Subsingleton U := by rw [hbot]; infer_instance
  obtain ⟨Q, hQ, _⟩ := subsingleton_layer_hamiltonian R.two_le_layers
    (restrictedLayerLabels (cyclicAuxiliaryLabels a (1+1)
      (cycleRunData R.runs R.labels) R.nonempty) U) R.connected
  obtain ⟨L, hL⟩ := R.lift Q
  have hq : Nat.card (G ⧸ K) ≤ 2 * C.length := by
    have ht : (Nat.card (G ⧸ K) : ℝ) ≤ 2 * (C.length : ℝ) := by linarith
    exact_mod_cast ht
  have hsize := K.index_mul_card
  rw [Subgroup.index_eq_card] at hsize
  have hl : C.length * Nat.card K ≤ 8 * L.length := by
    rw [show Nat.card K = _ from closure_card a]
    exact R.layers.trans (Nat.mul_le_mul_left _ (hQ.trans hL))
  refine ⟨L, ?_⟩
  calc
    Nat.card G = Nat.card (G ⧸ K) * Nat.card K := hsize.symm
    _ ≤ 2 * C.length * Nat.card K := Nat.mul_le_mul_right _ hq
    _ ≤ 16 * L.length := by rw [Nat.mul_assoc]; omega

/-- The constant is chosen before the group and the digraph. -/
theorem freeAbelianGroupBound (q : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ (G V : Type) [CommGroup G] [Finite G] [Finite V] [MulAction G V],
      ∀ X : Digraph V, (∀ g : G, ∀ x y, X (g • x) (g • y) ↔ X x y) →
      (∀ g : G, ∀ x : V, g • x = x → g = 1) → StronglyConnected X →
      2 ≤ Nat.card V → Nat.card (Quotient (MulAction.orbitRel G V)) ≤ q →
      ∃ C : Cycle X, Nat.card G ≤ M * C.length := by
  induction q with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro G V _ _ _ _ X _ hfree _ hn hq
    have h := free_action_cardinality hfree
    rw [Nat.eq_zero_of_le_zero hq, mul_zero] at h
    omega
  | succ q ih =>
    obtain ⟨M, hM, prev⟩ := ih
    let H := 24 * (q + 2)
    let B := M * H + 16
    have hb : 16 ≤ B := Nat.le_add_left _ _
    refine ⟨B, by omega, ?_⟩
    intro G V _ _ _ _ X hX hfree hsc hn hq
    let : Nontrivial V := finite_nontrivial_of_two_le_card hn
    have weaken : ∀ {L : Cycle X}, Nat.card G ≤ 16 * L.length →
        ∃ C : Cycle X, Nat.card G ≤ B * C.length :=
      fun {L} h => ⟨L, h.trans (Nat.mul_le_mul_right _ hb)⟩
    rcases subsingleton_or_nontrivial G with hG | hG
    · let : Subsingleton G := hG
      obtain ⟨L⟩ := stronglyConnected_cycle hsc
      apply weaken (L := L)
      rw [Nat.card_unique]
      have := L.two_le
      omega
    let : Nontrivial G := hG
    by_cases hq2 : 2 ≤ Nat.card (Quotient (MulAction.orbitRel G V))
    · obtain ⟨a, ⟨W⟩⟩ := semiregular_orbit_cycle_walk X hX hfree hsc hq2
      by_cases hk : elementClosure a = ⊤
      · obtain ⟨L, hL⟩ := semiregular_generating_voltage_cycle X hX hfree a W
          ((abelian_elementClosure a).symm.trans hk)
        apply weaken (L := L)
        rw [hL]
        nlinarith [W.two_le]
      by_cases ho : orderOf (QuotientGroup.mk' (elementCommutators a) a) ≤ H
      · let K := elementClosure a
        have hcard : Nat.card K ≤ H := (closure_card a).le.trans ho
        obtain ⟨J, hF, Y, hY, hInv, hFree, hOrbits, hTwo, hLift⟩ :=
          semiregular_cycle_reduction X hX hfree hsc a W K (mem_elementClosure a) hk
        let : Finite J := hF
        let : MulAction (G ⧸ K) ((G ⧸ K) × J) := coordinateMulAction (G ⧸ K) J
        obtain ⟨C, hC⟩ := prev (G ⧸ K) ((G ⧸ K) × J) Y hInv hFree hY hTwo
          (by rw [hOrbits]; have := W.two_le; omega)
        obtain ⟨L, hL⟩ := hLift C
        have hsize := K.index_mul_card
        rw [Subgroup.index_eq_card] at hsize
        refine ⟨L, ?_⟩
        calc
          Nat.card G = Nat.card (G ⧸ K) * Nat.card K := hsize.symm
          _ ≤ M * L.length * H := Nat.mul_le_mul (hC.trans (Nat.mul_le_mul_left _ hL)) hcard
          _ = M * H * L.length := by ring
          _ ≤ B * L.length := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      obtain ⟨L, hL⟩ := largeReturn X hX hfree hsc a W hk (by unfold H at ho; omega)
      exact weaken hL
    · have hq1 : Nat.card (Quotient (MulAction.orbitRel G V)) = 1 := by
        have h := free_action_cardinality hfree
        by_contra hn1
        have hz : Nat.card (Quotient (MulAction.orbitRel G V)) = 0 := by omega
        rw [hz, mul_zero] at h
        omega
      obtain ⟨S, hS, f, hf⟩ := one_orbit_cayley_presentation X hX hfree hsc hq1
      obtain ⟨L, hL, _⟩ := abelian_cayley_cycle S (cayley_stronglyConnected_generates S hS)
      apply weaken (L := L.map f hf)
      change Nat.card G ≤ 16 * L.length
      have h : (Nat.card G : ℝ) ≤ 16 * (L.length : ℝ) := by linarith
      exact_mod_cast h

/-- Appendix, free abelian action lemma. The order of the graph is at most
a constant depending only on the orbit bound times a simple cycle length. -/
theorem freeAbelian (q : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ (G V : Type) [CommGroup G] [Finite G] [Finite V] [MulAction G V],
      ∀ X : Digraph V, (∀ g : G, ∀ x y, X (g • x) (g • y) ↔ X x y) →
      (∀ g : G, ∀ x : V, g • x = x → g = 1) → StronglyConnected X →
      2 ≤ Nat.card V → Nat.card (Quotient (MulAction.orbitRel G V)) ≤ q →
      ∃ C : Cycle X, Nat.card V ≤ M * C.length := by
  obtain ⟨M, hM, h⟩ := freeAbelianGroupBound q
  refine ⟨M * (q + 1), Nat.mul_pos hM (Nat.succ_pos q), ?_⟩
  intro G V _ _ _ _ X hX hf hs hn hq
  obtain ⟨C, hC⟩ := h G V X hX hf hs hn hq
  refine ⟨C, ?_⟩
  rw [free_action_cardinality hf]
  exact (Nat.mul_le_mul hC (hq.trans (Nat.le_succ _))).trans (by rw [mul_right_comm])

end LinearCycles
