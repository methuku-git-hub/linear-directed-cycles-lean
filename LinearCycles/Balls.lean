module

public import DirectedCycles.FiniteTriplingStructure
public import DirectedCycles.NormalOrbitCycleLift

/-! Growth, transitive fibres, and small balls for the induced permutation group. -/

public section
open DirectedCycles
open scoped Classical Pointwise
namespace LinearCycles

variable {V G : Type} [Finite V] [Group G] [MulAction G V]

theorem ball_mono (R : Digraph V) (e : V) :
    Monotone (fun n => Nat.card (relationBall R e n)) := by
  intro a b h
  exact Nat.card_le_card_of_injective (Set.inclusion (relationBall_mono R e h))
    (Set.inclusion_injective _)

theorem ball_submul (R : Digraph V) (e : V)
    (hR : ∀ g : G, ∀ x y, R (g • x) (g • y) ↔ R x y)
    (ht : ∀ x y : V, ∃ g : G, g • x = y) (a b : ℕ) :
    Nat.card (relationBall R e (a+b)) ≤ Nat.card (relationBall R e a) *
      Nat.card (relationBall R e b) := by
  choose g hg using ht e
  have split : ∀ n : ℕ, ∀ z ∈ relationBall R e (a+n),
      ∃ x ∈ relationBall R e a, z ∈ relationBall R x n := by
    intro n
    induction n with
    | zero => exact fun z hz => ⟨z, hz, rfl⟩
    | succ n ih =>
      rintro z ⟨u, hu, hz⟩
      obtain ⟨v, hv, hw⟩ := ih u hu
      exact ⟨v, hv, u, hw, hz⟩
  let f : relationBall R e (a+b) → relationBall R e a × relationBall R e b :=
    fun z => by
      let x := (split b z z.property).choose
      have hx : x ∈ relationBall R e a ∧ z.val ∈ relationBall R x b :=
        (split b z z.property).choose_spec
      refine (⟨x, hx.1⟩, ⟨(g x)⁻¹ • z.val, ?_⟩)
      have ht' := ((relationBall_iff_reachWithin R x z.val b).mp hx.2).map
        (fun w => (g x)⁻¹ • w) (fun i j hij => (hR (g x)⁻¹ i j).mpr hij)
      rw [show (g x)⁻¹ • x = e from inv_smul_eq_iff.mpr (hg x).symm] at ht'
      exact (relationBall_iff_reachWithin R _ _ _).mpr ht'
  have he : ∀ z, g (f z).1.val • (f z).2.val = z.val := fun _ => smul_inv_smul _ _
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((he x).symm.trans (by rw [h, he]))
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hinj

theorem ball_power (R : Digraph V) (e : V)
    (hR : ∀ g : G, ∀ x y, R (g • x) (g • y) ↔ R x y)
    (ht : ∀ x y : V, ∃ g : G, g • x = y) (k s : ℕ) :
    Nat.card (relationBall R e (k*s)) ≤ Nat.card (relationBall R e s) ^ k := by
  induction k with
  | zero => simp [relationBall, Nat.card_coe_set_eq]
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (ball_submul R e hR ht _ _).trans (Nat.mul_le_mul_right _ ih)

theorem orbit_loss [Fintype V] (R : Digraph V) (e : V)
    (hR : ∀ g : G, ∀ x y, R (g • x) (g • y) ↔ R x y)
    (ht : ∀ x y : V, ∃ g : G, g • x = y) (H : Subgroup G) [H.Normal]
    (k : ℕ) (hk : 1 ≤ k) (hH : (H : Set G) ⊆ actionStepSet R e ^ k) :
    Nat.card V ≤ Nat.card (Quotient (MulAction.orbitRel H V)) * Nat.card (relationBall R e k) := by
  let Ω := Quotient (MulAction.orbitRel H V)
  let : MulAction G Ω := normalOrbitAction H
  let : Fintype Ω := Fintype.ofFinite _
  let π : V → Ω := Quotient.mk''
  have hπ : ∀ (g : G) x, π (g • x) = g • π x := fun _ _ => rfl
  have hq := equivariant_quotient_transitive π Quotient.mk''_surjective hπ ht
  let E := {x : V // π x = π e}
  have sub : ∀ x : E, x.val ∈ relationBall R e k := by
    rintro ⟨x, hx⟩
    obtain ⟨g, hg⟩ := normal_orbit_fibre_transitive H (Eq.symm hx)
    have hw := hH g.property
    rw [actionStepSet_pow R e hR ht k hk] at hw
    change g.val • e ∈ relationBall R e k at hw
    change g.val • e = x at hg
    exact hg ▸ hw
  have hb := Nat.card_le_card_of_injective (fun x : E => (⟨x.val, sub x⟩ : relationBall R e k))
    (by intro x y he; exact Subtype.ext (congrArg (fun z : relationBall R e k => z.val) he))
  have he : Nat.card V = Nat.card Ω * Nat.card E := by
    simp only [Nat.card_eq_fintype_card]
    exact card_eq_quotient_mul_fibre π _ (fun a => equivariant_equal_fibre_cards π hπ hq a (π e))
  exact he.le.trans (Nat.mul_le_mul_left _ hb)

theorem induced_generators [Finite G] (R : Digraph V) (e : V)
    (hs : ∀ x y, R x y → R y x)
    (hR : ∀ g : G, ∀ x y, R (g • x) (g • y) ↔ R x y)
    (ht : ∀ x y : V, ∃ g : G, g • x = y) (hc : StronglyConnected R)
    (H : Subgroup G) [H.Normal] :
    let := normalOrbitAction (V := V) H
    let Ω := Quotient (MulAction.orbitRel H V)
    let A := PermutationImage G Ω
    ∃ S : Set A, 1 ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ ∧
      ∀ s : ℕ, 1 ≤ s → Nat.card ↥(S^s) ≤ Nat.card (relationBall R e s) *
        Nat.card (MulAction.stabilizer A (Quotient.mk'' e : Ω)) := by
  let Ω := Quotient (MulAction.orbitRel H V)
  let : MulAction G Ω := normalOrbitAction H
  let A := PermutationImage G Ω
  let f : G →* A := (MulAction.toPermHom G Ω).rangeRestrict
  let π : V → Ω := Quotient.mk''
  let T := (actionStepSet R e : Set G)
  have hπ : ∀ (g : G) x, π (g • x) = g • π x := fun _ _ => rfl
  have hq := induced_action_transitive
    (equivariant_quotient_transitive π Quotient.mk''_surjective hπ ht)
  have hi : T⁻¹ = T := actionStepSet_inv R e hs hR
  have hg : Subgroup.closure T = ⊤ := actionStepSet_generates R e hR ht hc
  refine ⟨f '' T, ⟨1, actionStepSet_one R e, map_one _⟩, ?_, ?_, ?_⟩
  · have hsub : ∀ a ∈ f '' T, a⁻¹ ∈ f '' T := by
      rintro _ ⟨g, h, rfl⟩
      exact ⟨g⁻¹, by rw [← hi]; exact Set.inv_mem_inv.mpr h, map_inv f _⟩
    exact Set.ext fun a => ⟨fun h => by simpa using hsub a⁻¹ h, hsub a⟩
  · rw [← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective f
      (MonoidHom.rangeRestrict_surjective _)]
  · intro s hs'
    let B := relationBall R e s
    have sub : (f '' T)^s ⊆ {g : A | g • π e ∈ π '' B} := by
      rw [← Set.image_pow]
      rintro _ ⟨g, h, rfl⟩
      rw [show T ^ s = _ from actionStepSet_pow R e hR ht s hs'] at h
      exact ⟨g • e, h, rfl⟩
    have hcard := Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)
    change _ ≤ Nat.card {g : A // g • π e ∈ π '' B} at hcard
    rw [action_preimage_card (π e) hq] at hcard
    apply hcard.trans
    apply Nat.mul_le_mul_right
    simpa only [Nat.card_coe_set_eq] using Set.ncard_image_le (s := B) (f := π)

end LinearCycles
