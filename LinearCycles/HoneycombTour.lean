module

public import LinearCycles.Honeycomb

/-! A simple directed cycle with exactly five vertices for each of the
m² residue pairs, including when m = 2. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb
variable {m : ℕ} [NeZero m]

def cellAt (m k : ℕ) : Cell m :=
  (((k/m : ℕ) : ZMod m) - k,-((k/m : ℕ) : ZMod m))

theorem distinct : Function.Injective (fun i : Fin (m^2) => cellAt m i.val) := by
  intro i j h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [cellAt,neg_inj] at h1 h2
  rw [h2] at h1
  have h3 : (i.val : ZMod m) = j.val := sub_right_injective h1
  have hp := NeZero.pos m
  have hi : i.val/m < m := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [sq] using i.isLt)
  have hj : j.val/m < m := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [sq] using j.isLt)
  have hd := congrArg ZMod.val h2
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hd
  have hr := congrArg ZMod.val h3
  simp only [ZMod.val_natCast] at hr
  apply Fin.ext
  exact (Nat.mod_add_div i.val m).symm.trans (by rw [hd,hr,Nat.mod_add_div])

def choice (m k : ℕ) : Fin 3 := if m ∣ k+1 then 2 else 1

omit [NeZero m] in
theorem cell_step (k : ℕ) :
    cellAt m (k+1) = cellAt m k - d m (choice m k) := by
  by_cases h : m ∣ k+1
  · ext <;> simp [cellAt, choice,d,h,Nat.succ_div_of_dvd]
    ring
  · ext <;> simp [cellAt, choice,d,h,Nat.succ_div_of_not_dvd]
    ring

theorem last_cell : cellAt m (m^2) = cellAt m 0 := by
  have hp := NeZero.pos m
  simp [cellAt,sq,Nat.mul_div_cancel _ hp]

theorem cell_rotate (hm : 2 ≤ m) (i : Fin (m^2)) :
    cellAt m (finRotate _ i).val = cellAt m i.val - d m (choice m i.val) := by
  have hp : 1 < m^2 := by nlinarith
  rw [← cell_step,finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hp]
  by_cases h : i.val+1 < m^2
  · rw [Nat.mod_eq_of_lt h]
  rw [show i.val+1 = m^2 by omega,Nat.mod_self,last_cell]

def block (z w : Cell m) (i : Fin 3) : List (Vertex m) :=
  [A z 0, B z 0, B z 1, if i = 2 then B z 2 else A w 1, A w 2]

omit [NeZero m] in
theorem block_nodup (z w : Cell m) (i : Fin 3) : (block z w i).Nodup := by
  by_cases h : i = 2 <;> simp [block,h,A,B]

omit [NeZero m] in
theorem block_chain (z : Cell m) (i : Fin 3) (hi : i = 1 ∨ i = 2) :
    (block z (z-d m i) i).IsChain (graph m) := by
  have h0 : graph m (A z 0) (B z 0) := Or.inr (by simp [cross,A,B,across,d])
  rcases hi with rfl|rfl
  · simp only [block,show (1:Fin 3) ≠ 2 by decide,ite_false,List.isChain_cons_cons]
    exact ⟨h0,Or.inl rfl,Or.inr rfl,Or.inl rfl,.singleton _⟩
  · simp only [block,ite_true,List.isChain_cons_cons]
    exact ⟨h0,Or.inl rfl,Or.inl rfl,Or.inr rfl,.singleton _⟩

omit [NeZero m] in
theorem in_block (z w : Cell m) (i : Fin 3) {v : Vertex m} (hv : v ∈ block z w i) :
    v.1.2 = if v.1.1 ∨ v.2 = 0 then z else w := by
  by_cases h : i = 2 <;> simp [block,h] at hv <;>
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> simp [A,B]

theorem five_cycle (hm : 2 ≤ m) : ∃ C : Cycle (graph m), C.length = 5*m^2 := by
  let f := finRotate (m^2)
  let z := fun i : Fin (m^2) => cellAt m i.val
  let p := fun i => block (z i) (z (f i)) (choice m i.val)
  have hdis : ∀ i j, i ≠ j → (p i).Disjoint (p j) := by
    intro i j hij
    apply List.disjoint_left.mpr
    intro v hv hw
    have a := in_block _ _ _ hv
    have b := in_block _ _ _ hw
    split at a <;> rename_i h
    · rw [ite_eq_left h] at b
      exact hij (distinct (a.symm.trans b))
    · rw [ite_eq_right h] at b
      exact hij (f.injective (distinct (a.symm.trans b)))
  have hc : ∀ i, (p i).IsChain (graph m) := by
    intro i
    unfold p z f
    rw [cell_rotate hm i]
    apply block_chain
    unfold choice
    split <;> simp
  have hj : ∀ i, ∀ x ∈ (p i).getLast?, ∀ y ∈ (p (f i)).head?, graph m x y := by
    simp [p,block]
    intro i
    exact Or.inl (congrArg (A (z (f i))) (by decide : (0 : Fin 3) = 2+1))
  obtain ⟨C,hC,_⟩ := cycle_of_disjoint_segments (by nlinarith : 2 ≤ m^2) p
    (fun _ => by simp [p,block]) (fun _ => block_nodup _ _ _) hdis hc hj
  exact ⟨C,hC.trans (by simp [p,block,mul_comm])⟩

end LinearCycles.Honeycomb
