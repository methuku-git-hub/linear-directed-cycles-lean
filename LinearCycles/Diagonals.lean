module

public import LinearCycles.RowOrder

/-! Coordinates on the nonfixed part of a permutation using only zero,
east and north steps. All coordinate-sum levels have equal size. -/

@[expose] public section
open Equiv Equiv.Perm
namespace LinearCycles.Honeycomb

def Matching {m : ℕ} (p : Perm (Cell m)) :=
  ∀ z, p z = z ∨ p z = z + ((1:ZMod m),(0:ZMod m)) ∨ p z = z + ((0:ZMod m),(1:ZMod m))

namespace Matching

variable {m : ℕ} [NeZero m] {p : Perm (Cell m)}
def row (z : Cell m) := z.1 + z.2

def col (z : Cell m) : Fin m := ⟨z.1.val,z.1.val_lt⟩

def point (r : ZMod m) (i : Fin m) : Cell m := (i.val,r-i.val)

theorem coords (z : Cell m) : point (row z) (col z) = z := by simp [point,row,col]
omit [NeZero m] in
theorem row_point (r : ZMod m) (i : Fin m) : row (point r i) = r := by simp [point,row]
theorem col_point (r : ZMod m) (i : Fin m) : col (point r i) = i := by
  ext
  simp [point,col,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]

theorem coord_eq {x y : Cell m} (hr : row x = row y) (hc : col x = col y) : x = y := by
  exact (coords x).symm.trans (by rw [hr,hc,coords])

def sites (p : Perm (Cell m)) (r : ZMod m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => p (point r i) ≠ point r i)

omit [NeZero m] in
theorem membership (r : ZMod m) (i : Fin m) :
    i ∈ sites p r ↔ p (point r i) ≠ point r i := by simp [sites]

omit [NeZero m] in
theorem stable (p : Perm (Cell m)) (x : Cell m) : p (p x) ≠ p x ↔ p x ≠ x :=
  not_congr p.injective.eq_iff

def width (p : Perm (Cell m)) := (sites p 0).card

variable (P : Matching p)
include P

omit [NeZero m] in
theorem step {z : Cell m} (h : p z ≠ z) : row (p z) = row z + 1 := by
  rcases (P z).resolve_left h with e|e <;> rw [e] <;> simp [row] <;> abel

theorem row_le (r : ZMod m) : (sites p r).card ≤ (sites p (r+1)).card := by
  have hr : ∀ i ∈ sites p r, row (p (point r i)) = r+1 := fun i hi => by
    rw [P.step ((membership _ _).mp hi), row_point]
  refine Finset.card_le_card_of_injOn (fun i => col (p (point r i))) ?_ ?_
  · intro i hi
    apply (membership _ _).mpr
    rw [← hr i hi,coords]
    exact (stable _ _).mpr ((membership _ _).mp hi)
  · intro i hi j hj he
    have hx := p.injective (coord_eq ((hr i hi).trans (hr j hj).symm) he)
    simpa only [col_point] using congrArg col hx

theorem row_size (r : ZMod m) : (sites p r).card = width p := by
  let f := fun x => (sites p x).card
  have eq : ∀ r : ZMod m, f r = f (r+1) :=
    fun r => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := f)
      (g := fun r => f (r+1)) (fun t _ => P.row_le t)).mp
      (Equiv.sum_comp (Equiv.addRight (1:ZMod m)) f).symm r (Finset.mem_univ _)
  have he : ∀ i : ℕ, f (i:ZMod m) = f 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,← eq,ih]
  simpa only [ZMod.natCast_zmod_val,f,width] using he r.val

noncomputable def atRank (P : Matching p) (r : ZMod m) := (sites p r).orderIsoOfFin (P.row_size r)

noncomputable def listAt (P : Matching p) (r : ZMod m) (i : Fin (width p)) : Cell m := point r (P.atRank r i).val

theorem list_row (r : ZMod m) (i : Fin (width p)) : row (P.listAt r i) = r := row_point _ _
theorem list_col (r : ZMod m) (i : Fin (width p)) :
    col (P.listAt r i) = (P.atRank r i).val := col_point _ _
theorem active (r : ZMod m) (i : Fin (width p)) : p (P.listAt r i) ≠ P.listAt r i :=
  (membership _ _).mp (P.atRank r i).property

theorem sorted (r : ZMod m) : StrictMono (fun i => (P.listAt r i).1.val) := by
  intro i j hij
  change col (P.listAt r i) < col (P.listAt r j)
  rw [P.list_col,P.list_col]
  exact (P.atRank r).strictMono hij

noncomputable def chart (P : Matching p) : (ZMod m × Fin (width p)) ≃ {x // p x ≠ x} :=
  Equiv.ofBijective (fun a => ⟨P.listAt a.1 a.2,P.active _ _⟩) (by
    constructor
    · rintro ⟨r,i⟩ ⟨s,j⟩ h
      have he : P.listAt r i = P.listAt s j := congrArg Subtype.val h
      have hr : r = s := by simpa only [P.list_row] using congrArg row he
      subst s
      exact Prod.ext rfl (P.sorted r |>.injective <| congrArg (fun x : Cell m => x.1.val) he)
    · rintro ⟨x,hx⟩
      have hs : col x ∈ sites p (row x) := (membership _ _).mpr (by rwa [coords])
      obtain ⟨i,hi⟩ := (P.atRank (row x)).surjective ⟨col x,hs⟩
      exact ⟨(row x,i),Subtype.ext (show P.listAt (row x) i = x by rw [listAt,hi]; exact coords _)⟩)

theorem chart_apply (r : ZMod m) (i : Fin (width p)) : (P.chart (r,i)).val = P.listAt r i := rfl

end Matching
end LinearCycles.Honeycomb
