module

public import LinearCycles.Displacement

/-! A zero-displacement Hamiltonian polygon cannot occur for even m. -/

public section
open Equiv Equiv.Perm DirectedCycles
namespace LinearCycles.Honeycomb
open Matching
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem match_of_steps (p : Perm (Cell m)) (h : ∀ z, ∃ i, p z = z + d m i) :
    Matching p := by
  intro z
  obtain ⟨i,hi⟩ := h z
  fin_cases i
  · left; simpa [d] using hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem zero_even (hm : 2 ≤ m) (he : Even m)
    (σ : Perm (Node m)) (lab : Node m → Fin 3)
    (hs : ∀ u, σ u = across u (lab u))
    (hz : ∑ u, shift u.1 (lab u) = 0) : sign σ = 1 := by
  let F := fun b z => (σ (b,z)).2
  have hside : ∀ b z, (σ (b,z)).1 = !b := fun b z => by rw [hs]; rfl
  have hinj : ∀ b, Function.Injective (F b) := by
    intro b x y hx
    exact congrArg Prod.snd (σ.injective (Prod.ext ((hside b x).trans (hside b y).symm) hx))
  let t : Bool → Perm (Cell m) := fun b =>
    Equiv.ofBijective (F b) (Finite.injective_iff_bijective.mp (hinj b))
  let p := t false
  let q := (t true)⁻¹
  have hp : ∀ z, p z = z + d m (lab (false,z)) := by
    intro z
    change (σ (false,z)).2 = _
    rw [hs]
    rfl
  have hq : ∀ z, q z = z + d m (lab (true,q z)) := by
    intro z
    have eq : (σ (true,q z)).2 = z := (t true).apply_symm_apply _
    rw [hs] at eq
    exact sub_eq_iff_eq_add.mp eq
  have hP : Matching p := match_of_steps p (fun z => ⟨_,hp z⟩)
  have hQ : Matching q := match_of_steps q (fun z => ⟨_,hq z⟩)
  have disp : displacement p = displacement q := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at hz
    have h1 : (∑ z, shift false (lab (false,z))) = displacement p := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hp]
      exact (delta_step hm _ _).symm
    have h2 : (∑ z, shift true (lab (true,z))) = -displacement q := by
      rw [← Equiv.sum_comp q (fun z => shift true (lab (true,z))),displacement,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      have e : delta z (q z) = shift false (lab (true,q z)) := by
        exact (congrArg (delta z) (hq z)).trans (delta_step hm _ _)
      rw [e]
      rfl
    rw [h1,h2] at hz
    rw [add_comm,← sub_eq_add_neg] at hz
    exact sub_eq_zero.mp hz
  have heq := sign_equal hm hP hQ disp
  let flip : Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  let g : Perm (Node m) := Equiv.prodCongrLeft (fun _ => flip)
  have hg : sign g = 1 := by
    rw [show sign g = ∏ _z : Cell m, sign flip from sign_prodCongrLeft _,
      Finset.prod_const,Finset.card_univ,Fintype.card_prod,ZMod.card]
    obtain ⟨k,hk⟩ := he
    rw [hk,← two_mul,pow_mul, pow_mul,Int.units_sq,one_pow]
  have hσ : σ = g * Equiv.prodCongrRight t := by
    apply Equiv.ext
    rintro ⟨b,z⟩
    exact Prod.ext (hside b z) rfl
  change sign (t false) = sign ((t true)⁻¹) at heq
  rw [sign_inv] at heq
  rw [hσ,Perm.sign_mul,hg,one_mul,sign_prodCongrRight,Fintype.prod_bool,heq,← sq,Int.units_sq]

theorem no_even_polygon (hm : 2 ≤ m) (he : Even m)
    {E : ℕ → Vertex m} (P : Polygon E (2*m^2)) (hz : offset E (2*m^2) = 0) : False := by
  let h := 2*m^2
  let e : Fin h ≃ Node m := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨P.injective,by simp [Node,Cell,h,ZMod.card,sq]⟩)
  let lab := fun u => (E (e.symm u).val).2
  let σ : Perm (Node m) := (e.symm.trans (finRotate h)).trans e
  have hσ : ∀ i, e (finRotate h i) = σ (e i) := fun i => by simp [σ]
  have hpos : 1 < h := by unfold h; nlinarith
  let _ : NeZero h := ⟨by omega⟩
  have hl : ∀ i, lab (e i) = (E i.val).2 := fun i => by simp [lab]
  have hs : ∀ u, σ u = across u (lab u) := by
    intro u
    obtain ⟨i,rfl⟩ := e.surjective u
    rw [← hσ,hl]
    change (E (finRotate h i).val).1 = across (E i.val).1 (E i.val).2
    rw [finRotate_apply, Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hpos,periodic_mod E P.per,P.link]
  have hw : ∑ u, shift u.1 (lab u) = 0 := by
    rw [← Equiv.sum_comp e]
    simp only [hl]
    change (∑ i : Fin h, shift (E i.val).1.1 (E i.val).2) = 0
    rw [Fin.sum_univ_eq_sum_range (fun i => shift (E i).1.1 (E i).2)]
    exact hz
  have hsgn := (sign_eq_sign_of_equiv _ _ e hσ).trans (zero_even hm he σ lab hs hw)
  have ha : h-1 = 2*(m^2-1)+1 := by
    unfold h
    have : 0 < m^2 := by positivity
    omega
  rw [sign_finRotate,ha,pow_succ,pow_mul,
    Int.units_sq,one_pow,one_mul] at hsgn
  exact (by decide : (-1:ℤˣ) ≠ 1) hsgn

theorem even_exact (hm : 2 ≤ m) (he : Even m) :
    (∃ C : Cycle (graph m), C.length = 5*m^2) ∧ ∀ C : Cycle (graph m), C.length ≤ 5*m^2 := by
  refine ⟨five_cycle hm,?_⟩
  intro C
  by_contra! hb
  obtain ⟨E,P,hz⟩ := exceptional hm C hb
  exact no_even_polygon hm he P hz

end LinearCycles.Honeycomb
