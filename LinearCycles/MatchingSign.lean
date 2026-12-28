module

public import LinearCycles.Diagonals

/-! Signs of matchings, using the diagonal coordinates and the wrap
indicator. The formula includes the identity matching. -/

@[expose] public section
open Equiv Equiv.Perm
namespace LinearCycles.Honeycomb.Matching
variable {m : ℕ} [NeZero m] {p : Perm (Cell m)}

def wrap (z w : Cell m) := if w.1.val < z.1.val then (1:ℕ) else 0
def moves (p : Perm (Cell m)) := ∑ z, if p z = z then (0:ℕ) else 1
def wraps (p : Perm (Cell m)) := ∑ z, wrap z (p z)

noncomputable def nextRank (P : Matching p) (r : ZMod m) (i : Fin (width p)) :
    Fin (width p) :=
  (P.chart.symm ⟨p (P.listAt r i),(stable _ _).mpr (P.active r i)⟩).2

variable (P : Matching p)
include P

theorem target (r : ZMod m) (i : Fin (width p)) :
    P.listAt (r+1) (P.nextRank r i) = p (P.listAt r i) := by
  let x : {z // p z ≠ z} := ⟨p (P.listAt r i),(stable _ _).mpr (P.active r i)⟩
  obtain ⟨⟨s,j⟩,he⟩ := P.chart.surjective x
  have ha : P.listAt s j = p (P.listAt r i) := congrArg Subtype.val he
  have hr := congrArg row ha
  rw [P.list_row,P.step (P.active r i),P.list_row] at hr
  change P.listAt (r+1) (P.chart.symm x).2 = _
  rw [← he,P.chart.symm_apply_apply,← hr]
  exact ha

theorem next_inj (r : ZMod m) : Function.Injective (P.nextRank r) := by
  intro i j he
  have he' := congrArg (P.listAt (r+1)) he
  rw [P.target,P.target] at he'
  exact (P.sorted r).injective (congrArg (fun z : Cell m => z.1.val) (p.injective he'))

noncomputable def pass (P : Matching p) (r : ZMod m) : Perm (Fin (width p)) :=
  Equiv.ofBijective (P.nextRank r) (Finite.injective_iff_bijective.mp (P.next_inj r))

theorem pass_target (r : ZMod m) (i : Fin (width p)) :
    P.listAt (r+1) (P.pass r i) = p (P.listAt r i) := P.target r i

theorem pass_rotate (hm : 2 ≤ m) (r : ZMod m) :
    P.pass r = finRotate (width p) ^
      (∑ i, wrap (P.listAt r i) (p (P.listAt r i))) := by
  let _ : Fact (1 < m) := ⟨hm⟩
  have hs : ∀ i, (P.listAt (r+1) (P.pass r i)).1.val = (P.listAt r i).1.val ∨
      (P.listAt (r+1) (P.pass r i)).1.val = ((P.listAt r i).1.val+1)%m := by
    intro i
    rw [P.pass_target]
    rcases (P _).resolve_left (P.active r i) with h|h
    · right
      rw [h,Prod.fst_add,ZMod.val_add,ZMod.val_one]
    · left
      rw [h,Prod.fst_add,add_zero]
  simpa only [P.pass_target,wrap] using row_order hm (P.pass r) _ _ (P.sorted r)
    (P.sorted (r+1)) (fun i => (P.listAt r i).1.val_lt) hs

theorem sum_sites (f : Cell m → ℕ) (hz : ∀ z, p z = z → f z = 0) :
    (∑ z, f z) = ∑ r, ∑ i, f (P.listAt r i) := by
  have he : ∑ z : {z // ¬ p z ≠ z}, f z.val = 0 :=
    Finset.sum_eq_zero (fun z _ => hz z.val (not_not.mp z.property))
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => p z ≠ z) f,he,add_zero,
    ← Equiv.sum_comp P.chart (fun z => f z.val),Fintype.sum_prod_type]
  rfl

theorem num_moves : moves p = m * width p := by
  unfold moves
  rw [P.sum_sites _ (by intro z hz; simp [hz])]
  simp [P.active,ZMod.card]

theorem sign_formula (hm : 2 ≤ m) :
    sign p = sign (Equiv.addRight (1 : ZMod m)) ^ width p *
      sign (finRotate (width p)) ^ wraps p := by
  let T : Perm (ZMod m × Fin (width p)) :=
    Equiv.prodCongrLeft (fun _ => Equiv.addRight (1:ZMod m))
  let U : Perm (ZMod m × Fin (width p)) := Equiv.prodCongrRight P.pass
  have hsgn : sign (T*U) = sign p := by
    rw [← sign_subtypePerm p (stable p) (fun _ => id)]
    apply sign_eq_sign_of_equiv _ _ P.chart
    rintro ⟨r,i⟩
    exact Subtype.ext (P.pass_target r i)
  rw [← hsgn,Perm.sign_mul,show sign T = sign (Equiv.addRight (1:ZMod m)) ^ width p by
    simp [T,sign_prodCongrLeft],show sign U = ∏ r, sign (P.pass r) from sign_prodCongrRight _]
  unfold wraps
  rw [P.sum_sites _ (by intro z hz; simp [hz,wrap]),Finset.prod_congr rfl
    (fun r _ => congrArg sign (P.pass_rotate hm r))]
  simp only [map_pow,Finset.prod_pow_eq_pow_sum]

end LinearCycles.Honeycomb.Matching
