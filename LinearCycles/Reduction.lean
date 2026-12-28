module

public import LinearCycles.Scales
public import LinearCycles.Quotient
public import LinearCycles.FreeAbelian

/-! The complete finite deduction from the tripling theorem. -/

@[expose] public section
open DirectedCycles
open scoped Classical Pointwise
namespace LinearCycles

def undirected {V : Type*} (X : Digraph V) : Digraph V := fun x y => X x y ∨ X y x

def SmallGrowthBound : Prop :=
  ∃ K s₀ : ℕ, 1 ≤ K ∧ ∀ s : ℕ, s₀ ≤ s →
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      Nat.card (relationBall (undirected X) e s) * K ≤ s^3 →
      ∃ C : Cycle X, Nat.card V ≤ M * C.length

set_option maxHeartbeats 1000000 in
theorem reduction (input : FiniteTriplingStructure) : SmallGrowthBound := by
  obtain ⟨B, r, c, I, C, N, hB, hC, hN, str⟩ := input 27 (by decide)
  let d := 2*I+1
  let K := (3*N)^3 + B*(12*d)^3 + 1
  obtain ⟨M, hM, ab⟩ := freeAbelian I
  refine ⟨K, 12*d, Nat.le_add_left _ _, ?_⟩
  intro s hs
  let t := s / (6*d)
  let P := (s^3)^C
  let U := kernelCost B r c t
  refine ⟨M * (U+1) * (P+1) + 1, Nat.le_add_left _ _, ?_⟩
  intro V _ X e hn hconn hv hsmall
  let G := automorphismGroup X
  let R := undirected X
  let β := fun n => Nat.card (relationBall R e n)
  have hpos : ∀ k, 1 ≤ β k := fun k => (relationBall_card_bounds R e k).1
  have hm : Monotone β := ball_mono R e
  change β s * K ≤ s^3 at hsmall
  have small : β s ≤ s^3 := (Nat.le_mul_of_pos_right _ (by unfold K; omega : 0 < K)).trans hsmall
  have hs1 : β s * (3*N)^3 ≤ s^3 :=
    (Nat.mul_le_mul_left _ (show (3*N)^3 ≤ K by unfold K; omega)).trans hsmall
  have hs2 : β s * (B*(12*d)^3) < s^3 :=
    (Nat.mul_lt_mul_of_pos_left (show B*(12*d)^3 < K by unfold K; omega) (hpos s)).trans_le hsmall
  obtain ⟨m, hmn, hms, htrip⟩ := tripling_scale β hm hpos s N hN hs1
  have ht : ∀ u v : V, ∃ g : G, g • u = v := automorphismGroup_transitive X hv
  have hinv : ∀ g : G, ∀ u v, X (g • u) (g • v) ↔ X u v := automorphismGroup_invariant X
  have hsR : ∀ u v, R u v → R v u := fun _ _ h => Or.symm h
  have hR : ∀ g : G, ∀ u v, R (g • u) (g • v) ↔ R u v :=
    fun g u v => or_congr (hinv g u v) (hinv g v u)
  have hsc := (vertexTransitive_connected_iff_stronglyConnected hv).mp hconn
  obtain ⟨H, hH, hword, hquot⟩ := str G V R e hsR hR ht hconn m hmn htrip
  let _ : H.Normal := hH
  let Ω := Quotient (MulAction.orbitRel H V)
  let _ : MulAction G Ω := normalOrbitAction H
  let _ : Fintype Ω := Fintype.ofFinite _
  let π : V → Ω := Quotient.mk''
  let Y := QuotientDigraph X π
  let A := PermutationImage G Ω
  have hπ : ∀ (g : G) u, π (g • u) = g • π u := fun _ _ => rfl
  have htA : ∀ u v : Ω, ∃ g : A, g • u = v := induced_action_transitive
    (equivariant_quotient_transitive π Quotient.mk''_surjective hπ ht)
  have hY : ∀ g : A, ∀ u v, Y (g • u) (g • v) ↔ Y u v :=
    induced_action_invariant Y (equivariant_quotient_invariant X π hinv hπ)
  have hscY : StronglyConnected Y :=
    quotient_stronglyConnected X π Quotient.mk''_surjective hsc
  have hsize : Nat.card V ≤ Nat.card Ω * P := by
    refine (orbit_loss R e hR ht H (C*m) (by nlinarith) hword).trans (Nat.mul_le_mul_left _ ?_)
    have hms' : m ≤ s := by omega
    exact (ball_power R e hR ht C m).trans (Nat.pow_le_pow_left ((hm hms').trans small) _)
  obtain ⟨hstab, N', hNorm, hNil, hr, hc, hidx⟩ := hquot
  let _ : N'.Normal := hNorm
  let _ : Group.IsNilpotent N' := hNil
  obtain ⟨S, h1, hi, hg, hpow⟩ := induced_generators R e hsR hR ht hconn H
  have hd : 1 ≤ d := Nat.le_add_left _ _
  obtain ⟨ht1, ht2, ht3⟩ := cube_scale (β s) B d s hd hs hs2
  have hcard : Nat.card ↥(S ^ (6*d*t)) < t^3 :=
    ((hpow _ (by change 1 ≤ t at ht1; exact Nat.mul_pos (Nat.mul_pos (by decide) hd) ht1 : 1 ≤ 6*d*t)).trans
      (Nat.mul_le_mul (hm ht2) (hstab (π e)))).trans_lt ht3
  obtain ⟨L, hL, hLN, hl, hder, hfix⟩ :=
    smallNormalKernel N' (π e) htA B r c I t (hstab (π e)) hr hc hidx S h1 hi hg hcard
  let _ : L.Normal := hL
  obtain ⟨D, W, hD, hFinD, hFinW, act, Z, hZ, hf, hscZ, hq, hsizeZ, liftZ⟩ :=
    abelianQuotient Y hY (π e) htA hscY N' L hLN hder hfix
  let _ : CommGroup D := hD
  let _ : Finite D := hFinD
  let _ : Finite W := hFinW
  let _ : MulAction D W := act
  have htotal : Nat.card V ≤ Nat.card W * ((U+1) * (P+1)) := by
    rw [← mul_assoc]
    exact hsize.trans (Nat.mul_le_mul
      (hsizeZ.trans (Nat.mul_le_mul_left _ (hl.trans (Nat.le_succ U)))) (Nat.le_succ _))
  obtain ⟨cycle, hcycle⟩ : ∃ cycle : Cycle X, Nat.card W ≤ M * cycle.length := by
    by_cases hw : 2 ≤ Nat.card W
    · obtain ⟨z, hz⟩ := ab D W Z hZ hf hscZ hw (hq.trans hidx)
      obtain ⟨y, hy⟩ := liftZ z
      obtain ⟨x, hx⟩ := normal_orbit_cycle_lift X hinv ht H y
      exact ⟨x, hz.trans (Nat.mul_le_mul_left _ (hy.trans hx))⟩
    · let _ : Nontrivial V := finite_nontrivial_of_two_le_card hn
      obtain ⟨x⟩ := stronglyConnected_cycle hsc
      exact ⟨x, (show Nat.card W ≤ 1 by omega).trans
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := x.two_le; omega)))⟩
  refine ⟨cycle, htotal.trans ?_⟩
  calc
    _ ≤ M * cycle.length * ((U+1)*(P+1)) := Nat.mul_le_mul_right _ hcycle
    _ = M * (U+1) * (P+1) * cycle.length := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

end LinearCycles
