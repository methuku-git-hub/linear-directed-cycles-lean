module

public import LinearCycles.RouteTurns

/-! Short return routes. For a pair of coordinates, one choice of
orientation has total forward residue distance at most m. -/

@[expose] public section
namespace LinearCycles.Honeycomb
variable {m : ℕ}

def Short (a b : Node m) (k : ℕ) := ∃ l, route a l b ∧ l.length ≤ k

namespace Short
variable {a b c : Node m} {k t : ℕ}

theorem refl (a : Node m) : Short a a 0 := ⟨[],rfl,le_rfl⟩

theorem mono (h : Short a b k) (he : k ≤ t) : Short a b t := by
  obtain ⟨l,hl,hk⟩ := h
  exact ⟨l,hl,hk.trans he⟩

theorem add (h : Short a b k) (h' : Short b c t) : Short a c (k+t) := by
  obtain ⟨l,hl,hk⟩ := h
  obtain ⟨r,hr,ht⟩ := h'
  exact ⟨l++r,route_append.mpr ⟨b,hl,hr⟩,by simp; omega⟩

theorem step (a : Node m) (i : Fin 3) : Short a (across a i) 1 := ⟨[(a,i)],⟨rfl,rfl⟩,le_rfl⟩

theorem symm (h : Short a b k) : Short b a k := by
  obtain ⟨l,hl,ht⟩ := h
  apply Short.mono _ ht
  clear ht
  induction l generalizing a with
  | nil => rw [show a = b from hl]; exact refl _
  | cons x l ih =>
    rw [hl.1,List.length_cons]
    have hr : Short (dst x) x.1 1 := by
      simpa only [dst,across_twice] using step (dst x) x.2
    exact (ih hl.2).add hr

theorem inc (b : Bool) (z : Cell m) (i : Fin 3) : Short (b,z) (b,z+d m i) 2 := by
  cases b
  · have h := (step (false,z) i).add (step (across (false,z) i) 0)
    simpa [across,show d m 0 = 0 by rfl] using h
  · have h := (step (true,z) 0).add (step (across (true,z) 0) i)
    simpa [across,show d m 0 = 0 by rfl] using h

theorem advance (b : Bool) (z : Cell m) (x y : ℕ) :
    Short (b,z) (b,z+((x:ZMod m),(y:ZMod m))) (2*(x+y)) := by
  have first : ∀ t : ℕ, Short (b,z) (b,z+((t:ZMod m),(0:ZMod m))) (2*t) := by
    intro t
    induction t with
    | zero => simpa [show ((0:ZMod m),(0:ZMod m)) = (0:Cell m) by rfl] using refl (b,z)
    | succ t ih =>
      simpa [Nat.mul_succ,add_assoc,d,Prod.mk_add_mk] using ih.add (inc b _ 1)
  induction y with
  | zero => simpa using first x
  | succ y ih =>
    rw [← Nat.add_assoc, Nat.mul_succ]
    simpa [add_assoc,d,Prod.mk_add_mk] using ih.add (inc b _ 2)

theorem between [NeZero m] (b : Bool) (z w : Cell m) : Short (b,z) (b,w) (2*m) := by
  have dir : ∀ a c : Cell m, Short (b,a) (b,c) (2*((c-a).1.val+(c-a).2.val)) := by
    intro a c
    have he := advance b a (c-a).1.val (c-a).2.val
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Prod.mk.eta,add_sub_cancel] at he
    exact he
  have hn : ∀ t : ZMod m, t.val + (-t).val ≤ m := by
    intro t
    by_cases h : t = 0
    · simp [h]
    let _ : NeZero t := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero]
    have := t.val_lt
    omega
  by_cases h : (w-z).1.val+(w-z).2.val ≤ m
  · exact (dir z w).mono (by omega)
  apply (dir w z).symm.mono
  have hx := hn (w-z).1
  have hy := hn (w-z).2
  rw [← neg_sub w z,Prod.fst_neg,Prod.snd_neg]
  omega

end Short

theorem short_return [NeZero m] (a b : Node m) : Short a b (2*m+1) := by
  obtain ⟨i,z⟩ := a
  obtain ⟨j,w⟩ := b
  have ht := Short.between i z w
  by_cases h : i = j
  · subst j
    exact ht.mono (by omega)
  have hj : j = !i := by cases i <;> cases j <;> simp_all
  have he : across (i,w) 0 = (j,w) := by
    cases i <;> simp [hj,across,d]
  exact ht.add (he ▸ Short.step (i,w) 0)

end LinearCycles.Honeycomb
