module

public import LinearCycles.Boundary

/-! A rooted ordering of the selected hexagons for odd m. We use x and
the least residue of x+2y as coordinates. -/

@[expose] public section
namespace LinearCycles.Honeycomb.Face
variable {m k : ℕ} [NeZero m]
open scoped Classical

def shade (z : Cell m) := z.1 + z.2 + z.2
def col (z : Cell m) := z.1.val
def tone (z : Cell m) := (shade z).val
def select (x s : ℕ) : Prop := s%2 = 0 ∧ (0 < s ∨ x%2 = 1)

noncomputable def tree (m : ℕ) [NeZero m] :=
  Finset.univ.filter (fun z : Cell m => select (col z) (tone z))

@[simp] theorem in_tree (z : Cell m) : z ∈ tree m ↔ select (col z) (tone z) := by simp [tree]

def key (z : Cell m) : ℕ ×ₗ ℕ :=
  toLex (col z, if col z % 2 = 0 then m-1-tone z else tone z)

def parent (m x s : ℕ) : Side :=
  if x%2 = 0 then (if s = m-1 then (false,0) else (true,1))
  else (if s = 0 then (true,2) else (false,1))

def Root (z : Cell m) : Prop := col z = 0 ∧ tone z = m-1

def recover (k : ℕ) (x y : ZMod m) : Cell m := (x, ((k:ZMod m)+1)*(y-x))

omit [NeZero m] in
theorem double_inv (hk : m = 2*k+1) : (2:ZMod m) * ((k:ZMod m)+1) = 1 := by
  have he : (2:ZMod m)*k+1 = 0 := by
    have h := ZMod.natCast_self m
    conv at h => lhs; arg 1; rw [hk]
    push_cast at h
    exact h
  linear_combination he

omit [NeZero m] in
theorem recover_shade (hk : m = 2*k+1) (x y : ZMod m) : shade (recover k x y) = y := by
  change x + ((k:ZMod m)+1)*(y-x) + ((k:ZMod m)+1)*(y-x) = y
  rw [add_assoc,← two_mul,← mul_assoc,double_inv hk,one_mul,add_sub_cancel]

theorem key_inj (hk : m = 2*k+1) : Function.Injective (key (m := m)) := by
  have he : ∀ z : Cell m, recover k z.1 (shade z) = z := by
    intro z
    refine Prod.ext rfl ?_
    change ((k:ZMod m)+1)*(z.1+z.2+z.2-z.1) = z.2
    rw [show z.1+z.2+z.2-z.1 = 2*z.2 by ring,← mul_assoc,mul_comm _ 2,double_inv hk,one_mul]
  intro z w h
  have h' := congrArg ofLex h
  simp only [key,ofLex_toLex,Prod.mk.injEq] at h'
  have hz : tone z < m := (shade z).val_lt
  have hw : tone w < m := (shade w).val_lt
  have ht : tone z = tone w := by split_ifs at h' <;> omega
  have hx : z.1 = w.1 := ZMod.val_injective _ h'.1
  have hs : shade z = shade w := ZMod.val_injective _ ht
  exact (he z).symm.trans (by rw [hx,hs,he])

def code (m k : ℕ) [NeZero m] : (ZMod m × Fin k ⊕ Fin k) → ℕ × ℕ
  | .inl (x,t) => (x.val, 2*t.val+2)
  | .inr x => (2*x.val+1,0)

theorem code_inj : Function.Injective (code m k) := by
  rintro (⟨x,t⟩|x) (⟨y,s⟩|y) he <;> simp only [code,Prod.mk.injEq] at he
  · exact congrArg Sum.inl (Prod.ext (ZMod.val_injective _ he.1) (show t = s from Fin.ext (by omega)))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem code_properties (hk : m = 2*k+1) (i : ZMod m × Fin k ⊕ Fin k) :
    (code m k i).1 < m ∧ (code m k i).2 < m ∧ select (code m k i).1 (code m k i).2 := by
  rcases i with ⟨x,t⟩ | x
  · have := x.val_lt
    simp only [code,select]
    omega
  · simp only [code,select]
    refine ⟨by omega,by omega,by decide,Or.inr ?_⟩
    omega

theorem tree_size (hk : m = 2*k+1) : m*k + k ≤ (tree m).card := by
  let I := ZMod m × Fin k ⊕ Fin k
  let F : I → Cell m := fun i => recover k (code m k i).1 (code m k i).2
  have hF : ∀ i, (col (F i),tone (F i)) = code m k i := by
    intro i
    obtain ⟨hx,hy,_⟩ := code_properties hk i
    rw [tone,show shade (F i) = _ from recover_shade hk _ _]
    simp only [col,F,recover,ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  have hi : Function.Injective F := fun i j he =>
    code_inj ((hF i).symm.trans (by rw [he,hF]))
  have hf : ∀ i, F i ∈ tree m := by
    intro i
    rw [in_tree,show col (F i) = _ from congrArg Prod.fst (hF i),
      show tone (F i) = _ from congrArg Prod.snd (hF i)]
    exact (code_properties hk i).2.2
  have hh := Finset.card_le_card_of_injOn F (s := Finset.univ) (t := tree m)
    (fun i _ => hf i) hi.injOn
  simpa [I,ZMod.card] using hh

end LinearCycles.Honeycomb.Face
