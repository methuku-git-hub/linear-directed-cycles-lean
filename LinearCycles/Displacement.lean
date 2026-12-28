module

public import LinearCycles.MatchingSign

/-! In a monotone matching the first component of total displacement
is m times the number of wraps, and the sum of its two components is
the number of moving cells. These two numbers determine the sign. -/

@[expose] public section
open Equiv Equiv.Perm
namespace LinearCycles.Honeycomb.Matching
variable {m : ℕ} [NeZero m]

def dx (z w : Cell m) : ℤ := (w.1.val:ℤ) - z.1.val + m * (wrap z w : ℤ)
def delta (z w : Cell m) : Vec :=
  (dx z w, (if w = z then (0:ℤ) else 1) - dx z w)

theorem east (hm : 2 ≤ m) (z : Cell m) :
    dx z (z + ((1:ZMod m),(0:ZMod m))) = 1 := by
  let _ : Fact (1 < m) := ⟨hm⟩
  simp only [dx,wrap,Prod.fst_add,ZMod.val_add,ZMod.val_one]
  have := z.1.val_lt
  by_cases h : z.1.val+1 < m
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega)]
    simp
  · have he : z.1.val+1 = m := by omega
    rw [he,Nat.mod_self,ite_eq_left (by omega)]
    rw [Nat.cast_zero,Nat.cast_one,mul_one]
    omega

theorem delta_step (hm : 2 ≤ m) (z : Cell m) (i : Fin 3) :
    delta z (z+d m i) = shift false i := by
  let _ : Fact (1 < m) := ⟨hm⟩
  have hn : (1:ZMod m) ≠ 0 := one_ne_zero
  fin_cases i
  · simp [delta,d,dx,wrap,shift]
  · have h1 : z + d m 1 ≠ z := by
      intro e
      have h := congrArg Prod.fst e
      simp [d,hn] at h
    change delta z (z+d m 1) = (1,0)
    unfold delta
    rw [ite_eq_right h1,show dx z (z+d m 1) = 1 from east hm z]
    simp
  · have h2 : z + d m 2 ≠ z := by
      intro e
      have h := congrArg Prod.snd e
      simp [d,hn] at h
    change delta z (z+d m 2) = (0,1)
    unfold delta
    rw [ite_eq_right h2]
    simp [d,dx,wrap]

def displacement (p : Perm (Cell m)) := ∑ z, delta z (p z)

theorem disp_x (p : Perm (Cell m)) :
    (displacement p).1 = (m:ℤ)*wraps p := by
  simp only [displacement,Prod.fst_sum,delta,dx,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    wraps,Nat.cast_sum,Finset.mul_sum]
  have he := Equiv.sum_comp p (fun z : Cell m => (z.1.val:ℤ))
  rw [he,sub_self,zero_add]

theorem disp_sum (p : Perm (Cell m)) :
    (displacement p).1 + (displacement p).2 = (moves p : ℤ) := by
  simp only [displacement,Prod.fst_sum,Prod.snd_sum,delta,← Finset.sum_add_distrib,
    moves,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  apply Finset.sum_congr rfl
  intro z _
  split <;> ring

theorem sign_equal (hm : 2 ≤ m) {p q : Perm (Cell m)} (P : Matching p) (Q : Matching q)
    (he : displacement p = displacement q) : sign p = sign q := by
  have hx := congrArg Prod.fst he
  rw [disp_x,disp_x] at hx
  have h1 : wraps p = wraps q := by
    have hp : (m:ℤ) ≠ 0 := by omega
    exact_mod_cast mul_left_cancel₀ hp hx
  have h2 : (moves p : ℤ) = moves q := by rw [← disp_sum,← disp_sum,he]
  have h3 : moves p = moves q := by omega
  rw [P.num_moves,Q.num_moves] at h3
  have hw := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h3
  rw [P.sign_formula hm,Q.sign_formula hm,h1,hw]

end LinearCycles.Honeycomb.Matching
