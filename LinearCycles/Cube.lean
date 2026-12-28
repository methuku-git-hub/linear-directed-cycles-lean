module

public import DirectedCycles.RelativeCentralSeries

/-!
A small word ball bounds the derived group. It suffices to count in the
class-two quotient. Relative exponent propagation handles every later layer.
-/

public section

open DirectedCycles
open scoped commutatorElement Pointwise IsMulCommutative
namespace LinearCycles

section ClassTwo

variable {Q : Type*} [Group Q] (hc : commutator Q ≤ Subgroup.center Q)

include hc

private def bracket (hc : commutator Q ≤ Subgroup.center Q) (x : Q) : Q →* Q :=
  (Subgroup.center Q).subtype.comp (centralCommutatorRightHom ⊤ hc ⟨x, trivial⟩)

private theorem bracket_apply (x y : Q) : bracket hc x y = ⁅x, y⁆ := rfl

private theorem bracket_center (x z : Q) (hz : z ∈ Subgroup.center Q) :
    bracket hc x z = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz x)

/-- Distinct short triples give distinct words already in the class-two quotient. -/
theorem cube_injective (x y : Q) (t : ℕ) (ht : t ≤ orderOf ⁅x, y⁆) :
    Function.Injective (fun p : Fin t × Fin t × Fin t =>
      x ^ p.1.val * y ^ p.2.1.val * ⁅x,y⁆ ^ p.2.2.val) := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
  change x ^ i.val * y ^ j.val * ⁅x,y⁆ ^ k.val =
    x ^ i'.val * y ^ j'.val * ⁅x,y⁆ ^ k'.val at h
  have hz : ⁅x,y⁆ ∈ Subgroup.center Q :=
    hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have inj : ∀ {a b : Fin t}, ⁅x,y⁆ ^ a.val = ⁅x,y⁆ ^ b.val → a = b :=
    fun {a b} he => Fin.ext (pow_injOn_Iio_orderOf (a.isLt.trans_le ht) (b.isLt.trans_le ht) he)
  have hj := congrArg (bracket hc x) h
  simp only [map_mul, map_pow, bracket_center hc x _ hz, bracket_apply hc x x,
    commutatorElement_self, one_pow, one_mul, mul_one, bracket_apply hc x y] at hj
  have ej : j = j' := inj hj
  subst j'
  have hi := congrArg (bracket hc y) h
  simp only [map_mul, map_pow, bracket_center hc y _ hz, bracket_apply hc y y,
    commutatorElement_self, one_pow, mul_one, bracket_apply hc y x,
    ← commutatorElement_inv x y, inv_pow, inv_inj] at hi
  have ei : i = i' := inj hi
  subst i'
  have ek : k = k' := inj (mul_left_cancel h)
  subst k'
  rfl

private theorem generated_exponent (T : Set Q) (hT : Subgroup.closure T = ⊤)
    (e : ℕ) (h : ∀ x ∈ T, ∀ y ∈ T, ⁅x,y⁆ ^ e = 1) :
    ∀ u : commutator Q, u ^ e = 1 := by
  have extend : ∀ x : Q, (∀ y ∈ T, ⁅x,y⁆ ^ e = 1) → ∀ y : Q, ⁅x,y⁆ ^ e = 1 := by
    intro x hx y
    let f := centralCommutatorRightHom ⊤ hc ⟨x, trivial⟩
    have hp : ∀ z ∈ T, f z ^ e = 1 := fun z hz => Subtype.ext (hx z hz)
    have hpow := commutative_image_exponent_of_generators (A := Subgroup.center Q) f T hT e hp y
    exact congrArg (fun w : Subgroup.center Q => w.val) hpow
  have hall : ∀ x y : Q, ⁅x,y⁆ ^ e = 1 := by
    intro x
    apply extend
    intro y hy
    rw [← commutatorElement_inv, inv_pow, extend y (h y hy), inv_one]
  apply central_commutator_subgroup_pow_of_pow_central ⊤ hc e
  intro x
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← bracket_apply hc, map_pow, bracket_apply]
  exact hall y x.val

end ClassTwo

/-- If every short generator commutator has order at most t modulo the
third term of the lower central series, the whole derived group is bounded. -/
theorem derived_of_generator_orders {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N]
    (T : Set N) (hT : Subgroup.closure T = ⊤) (r c t : ℕ)
    (hr : Group.rank N ≤ r) (hc : Group.nilpotencyClass N ≤ c)
    (h : ∀ x ∈ T, ∀ y ∈ T,
      orderOf (QuotientGroup.mk' (lowerSeries N 2) ⁅x,y⁆) ≤ t) :
    Nat.card (commutator N) ≤ t.factorial ^ (c * ∑ i ∈ Finset.range c, r ^ (i+1)) := by
  let Q := N ⧸ lowerSeries N 2
  let q := QuotientGroup.mk' (lowerSeries N 2)
  have hsur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hgen : Subgroup.closure (q '' T) = ⊤ := by
    rw [← MonoidHom.map_closure, hT, Subgroup.map_top_of_surjective q hsur]
  have hz : commutator Q ≤ Subgroup.center Q := lowerSeries_central_mod_next N 1
  have hp : ∀ u : commutator Q, u ^ t.factorial = 1 := by
    apply generated_exponent hz _ hgen
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_commutatorElement]
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial (orderOf_pos _) (h x hx y hy))
  apply normal_subgroup_order_of_relative_exponent (commutator N) r c _ hr hc
    (Nat.factorial_pos _)
  intro u
  have hmem : q u.val ∈ commutator Q := by
    have him : q u.val ∈ (lowerSeries N 1).map q := ⟨u.val, u.property, rfl⟩
    rw [lowerSeries_map q hsur] at him
    exact him
  change u.val ^ t.factorial ∈ lowerSeries N 2
  apply (QuotientGroup.eq_one_iff _).mp
  change q (u.val ^ t.factorial) = 1
  rw [map_pow]
  exact congrArg Subtype.val (hp ⟨q u.val, hmem⟩)

private theorem word_mem {G : Type*} [Group G] (S : Set G) (h1 : 1 ∈ S) (hi : S⁻¹ = S)
    (d t : ℕ) {x y : G} (hx : x ∈ S ^ d) (hy : y ∈ S ^ d)
    (i j k : Fin t) :
    x ^ i.val * y ^ j.val * ⁅x,y⁆ ^ k.val ∈ S ^ (6*d*t) := by
  have hinv : ∀ z ∈ S ^ d, z⁻¹ ∈ S ^ d := by
    intro z hz
    have h := Set.inv_mem_inv.mpr hz
    rwa [← inv_pow, hi] at h
  have hz := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (hinv x hx)) (hinv y hy)
  rw [← pow_add, ← pow_add, ← pow_add, ← commutatorElement_def] at hz
  have raise : ∀ {z : G} {a : ℕ}, z ∈ S ^ a → ∀ b : Fin t, z ^ b.val ∈ S ^ (a*t) :=
    fun {z a} h b => by
      rw [pow_mul]
      exact Set.pow_subset_pow_right (Set.one_mem_pow h1) b.isLt.le (Set.pow_mem_pow h)
  have hh := Set.mul_mem_mul (Set.mul_mem_mul (raise hx i) (raise hy j)) (raise hz k)
  rw [← pow_add, ← pow_add, show d*t + d*t + (d+d+d+d)*t = 6*d*t by ring] at hh
  exact hh

/-- A cubic obstruction, with all radii and the finite group explicit. -/
theorem derived_of_small_ball {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [Group.IsNilpotent N] (S : Set G) (h1 : 1 ∈ S) (hi : S⁻¹ = S)
    (r c d t : ℕ) (hr : Group.rank N ≤ r) (hc : Group.nilpotencyClass N ≤ c)
    (hgen : Subgroup.closure (N.subtype ⁻¹' (S ^ d)) = ⊤)
    (hsmall : Nat.card ↥(S ^ (6*d*t)) < t^3) :
    Nat.card (commutator N) ≤ t.factorial ^ (c * ∑ i ∈ Finset.range c, r ^ (i+1)) := by
  apply derived_of_generator_orders _ hgen _ _ _ hr hc
  intro x hx y hy
  by_contra! h
  let q := QuotientGroup.mk' (lowerSeries N 2)
  have horder : t ≤ orderOf ⁅q x, q y⁆ := by rw [← map_commutatorElement]; exact h.le
  let f : Fin t × Fin t × Fin t → ↥(S ^ (6*d*t)) := fun p =>
    ⟨x.val ^ p.1.val * y.val ^ p.2.1.val * ⁅x.val,y.val⁆ ^ p.2.2.val,
      word_mem S h1 hi d t hx hy p.1 p.2.1 p.2.2⟩
  have hinj : Function.Injective f := by
    intro p p' he
    apply cube_injective (lowerSeries_central_mod_next (↥N) 1) (q x) (q y) t horder
    have hw : x ^ p.1.val * y ^ p.2.1.val * ⁅x,y⁆ ^ p.2.2.val =
        x ^ p'.1.val * y ^ p'.2.1.val * ⁅x,y⁆ ^ p'.2.2.val :=
      Subtype.ext (congrArg (fun z : ↥(S ^ (6*d*t)) => z.val) he)
    simpa only [map_mul, map_pow, map_commutatorElement] using congrArg q hw
  have hcub := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_two, ← pow_succ'] at hcub
  exact hsmall.not_ge hcub

end LinearCycles
