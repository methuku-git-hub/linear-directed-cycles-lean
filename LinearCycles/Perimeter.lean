module

public import LinearCycles.Layered
public import DirectedCycles.SemiregularOrbitCycles

/-! Parity obstruction for every number of layers. -/

public section

open DirectedCycles Equiv Equiv.Perm
namespace LinearCycles.Layered

variable {m : ℕ} [NeZero m]

private theorem sign_translate (a : Symbol) : sign (Equiv.addRight a) = 1 := by
  let f := Equiv.prodCongrLeft (fun _ : Fin 2 => Equiv.addRight a.1)
  let g := Equiv.prodCongrRight (fun _ : Fin 2 => Equiv.addRight a.2)
  have h : Equiv.addRight a = g * f := rfl
  rw [h, Perm.sign_mul, sign_prodCongrRight, sign_prodCongrLeft]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.units_sq, one_mul]

private def advance (m : ℕ) : Equiv.Perm (Vertex m) :=
  Equiv.prodCongrLeft (fun i : Label => Equiv.addRight ((1 : ZMod m), step i))

private theorem advance_sign : sign (advance m) = 1 := by
  rw [advance, sign_prodCongrLeft]
  apply Finset.prod_eq_one
  intro i _
  let f := Equiv.prodCongrLeft (fun _ : Symbol => Equiv.addRight (1 : ZMod m))
  let g := Equiv.prodCongrRight (fun _ : ZMod m => Equiv.addRight (step i))
  have h : Equiv.addRight ((1 : ZMod m),step i) = g * f := rfl
  rw [h, Perm.sign_mul, sign_prodCongrRight, sign_prodCongrLeft]
  simp only [sign_translate, Finset.prod_const, Finset.card_univ, one_pow, one_mul,
    Symbol, Fintype.card_prod, Fintype.card_fin, pow_mul, Int.units_sq]

/-- Every permutation following only arcs is even. -/
theorem successor_even (p : Equiv.Perm (Vertex m)) (hp : ∀ x, graph m x (p x)) :
    sign p = 1 := by
  let q := p * (advance m)⁻¹
  have hq : ∀ x : Vertex m, (q x).1 = x.1 ∧ (q x).2 ≠ x.2 := by
    intro x
    obtain ⟨y, rfl⟩ := (advance m).surjective x
    have hy : q (advance m y) = p y := by simp [q]
    rw [hy]
    exact ⟨Prod.ext (hp y).1 (hp y).2.1, (hp y).2.2⟩
  let t := fun (x : ZMod m × Symbol) (i : Label) => (q (x,i)).2
  have ht : ∀ x, Function.Injective (t x) := by
    intro x i j he
    have he' : q (x,i) = q (x,j) := Prod.ext ((hq (x,i)).1.trans (hq (x,j)).1.symm) he
    exact congrArg Prod.snd (q.injective he')
  let r : ZMod m × Symbol → Equiv.Perm Label := fun x => Equiv.ofBijective (t x) (Finite.injective_iff_bijective.mp (ht x))
  have eq : q = Equiv.prodCongrRight r := by
    apply Equiv.ext
    rintro ⟨x,i⟩
    exact Prod.ext (hq (x,i)).1 rfl
  have heven : sign q = 1 := by
    rw [eq,sign_prodCongrRight]
    apply Finset.prod_eq_one
    intro x _
    have hall : (r x).support = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      exact mem_support.mpr (hq (x,i)).2
    apply IsThreeCycle.sign
    rw [← card_support_eq_three_iff, hall, Finset.card_univ, Fintype.card_fin]
  simpa only [q, Perm.sign_mul, map_inv, advance_sign, inv_one, mul_one] using heven

theorem not_hamiltonian (C : Cycle (graph m)) : C.length ≠ 12*m := by
  intro h
  have hb : Function.Bijective C.vertex :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨C.vertex.injective, by rw [Fintype.card_fin, card, h]⟩
  let e := Equiv.ofBijective C.vertex hb
  let p : Equiv.Perm (Vertex m) := (e.symm.trans (finRotate C.length)).trans e
  have hp : ∀ i, e (finRotate C.length i) = p (e i) := by
    intro i
    simp [p]
  have he : sign p = 1 := by
    apply successor_even
    intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    rw [← hp]
    exact C.arc i
  have hs := (sign_eq_sign_of_equiv _ _ e hp).trans he
  rw [sign_finRotate] at hs
  have hm : m ≠ 0 := NeZero.ne _
  rw [show C.length - 1 = 2 * (6*m - 1) + 1 by omega, pow_succ, pow_mul,
    Int.units_sq, one_pow, one_mul] at hs
  exact (by decide : (-1 : ℤˣ) ≠ 1) hs

theorem cycle_bound (C : Cycle (graph m)) : C.length ≤ 11*m := by
  have hd := C.phase_length_dvd m (fun x => x.1.1) (fun _ _ h => h.1)
  have hl := C.length_le_card
  rw [card] at hl
  have hh := lt_of_le_of_ne hl (not_hamiltonian C)
  obtain ⟨k, hk⟩ := hd
  rw [hk, mul_comm m] at hh ⊢
  exact Nat.mul_le_mul_right _ (show k ≤ 11 by have := Nat.lt_of_mul_lt_mul_right hh; omega)

end LinearCycles.Layered

namespace LinearCycles

/-- Theorem 1.1(i). There is a longest cycle, and even this cycle misses
at least m vertices. This includes one layer. -/
theorem perimeter_layered (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (X : Digraph V), Fintype.card V = 12*m ∧
      Loopless X ∧ Connected X ∧ VertexTransitive X ∧
      (∃ C : Cycle X, ∀ D : Cycle X, D.length ≤ C.length ∧ m ≤ Fintype.card V - C.length) := by
  let _ : NeZero m := ⟨by omega⟩
  let V := Layered.Vertex m
  let X := Layered.graph m
  have hc := Layered.connected m
  have ht := Layered.transitive m
  have hn : 2 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card, Layered.card]; omega
  let _ : Nontrivial V := finite_nontrivial_of_two_le_card hn
  obtain ⟨C⟩ := stronglyConnected_cycle ((vertexTransitive_connected_iff_stronglyConnected ht).mp hc)
  refine ⟨V, inferInstance, X, Layered.card m, Layered.loopless m, hc, ht, ?_⟩
  classical
  let s := Finset.range (11*m + 1) |>.filter (fun k => ∃ D : Cycle X, D.length = k)
  have mem : ∀ D : Cycle X, D.length ∈ s := fun D =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Layered.cycle_bound D)), D, rfl⟩
  have hs : s.Nonempty := ⟨C.length, mem C⟩
  obtain ⟨L, hL⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
  refine ⟨L, fun D => ⟨by rw [hL]; exact s.le_max' _ (mem D), ?_⟩⟩
  rw [Layered.card]
  have := Layered.cycle_bound L
  omega

end LinearCycles
