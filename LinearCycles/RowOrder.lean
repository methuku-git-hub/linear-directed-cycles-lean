module

public import LinearCycles.CycleUpper

/-! A monotone matching from one diagonal row to the next preserves the
order, up to a single wrap at the last occupied site. -/

@[expose] public section
open Equiv Equiv.Perm
namespace LinearCycles.Honeycomb

theorem mono_perm {k : ℕ} (p : Perm (Fin k)) (h : StrictMono p) : p = 1 := by
  apply Equiv.ext
  intro i
  have h' : ∀ j, j ≤ p j := fun j => h.id_le j
  have hs : ∀ j, (j : Fin k).val ≤ (p j).val := fun j => h' j
  exact Fin.ext (((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun j _ => hs j)).mp (Equiv.sum_comp p Fin.val).symm i (Finset.mem_univ _)).symm)

/-- X and Y are increasing lists of positions before and after the
matching. A position stays or increases by one modulo m. -/
theorem row_order {k m : ℕ} (hm : 2 ≤ m) (p : Perm (Fin k)) (X Y : Fin k → ℕ)
    (hx : StrictMono X) (hy : StrictMono Y)
    (hb : ∀ i, X i < m)
    (hs : ∀ i, Y (p i) = X i ∨ Y (p i) = (X i+1)%m) :
    p = finRotate k ^ (∑ i, if Y (p i) < X i then (1:ℕ) else 0) := by
  let w := fun i => Y (p i) < X i
  have wrap : ∀ i, w i → X i = m-1 ∧ Y (p i) = 0 := by
    intro i h
    unfold w at h
    have hi := hb i
    rcases hs i with e|e
    · omega
    by_cases h' : X i+1 < m
    · rw [Nat.mod_eq_of_lt h'] at e
      omega
    rw [show X i+1 = m by omega,Nat.mod_self] at e
    omega
  have increase : ∀ i j, i < j → ¬ w j → p i < p j := by
    intro i j hij hj
    have hij' := hx hij
    change ¬ Y (p j) < X j at hj
    have he : Y (p i) ≤ X i+1 := by
      rcases hs i with e|e
      · omega
      · exact e.trans_le (Nat.mod_le _ _)
    exact lt_of_le_of_ne (hy.le_iff_le.mp (by omega : Y (p i) ≤ Y (p j)))
      (p.injective.ne hij.ne)
  by_cases hw : ∃ i, w i
  · obtain ⟨a,ha⟩ := hw
    have ha' := wrap a ha
    have last : ∀ j, j ≤ a := by
      intro j
      by_contra! h
      have := hx h
      have := hb j
      omega
    have first : ∀ j, p a ≤ j := fun j => hy.le_iff_le.mp (by rw [ha'.2]; exact Nat.zero_le _)
    have uniq : ∀ j, w j ↔ j = a := by
      intro j
      exact ⟨fun h => hx.injective ((wrap j h).1.trans ha'.1.symm),fun e => e.symm ▸ ha⟩
    have sum : (∑ i, if Y (p i) < X i then (1:ℕ) else 0) = 1 := by
      change (∑ i, if w i then (1:ℕ) else 0) = 1
      simp [uniq]
    rw [sum,pow_one]
    by_cases hk : k ≤ 1
    · ext i
      omega
    have hk' : 1 < k := by omega
    let _ : NeZero k := ⟨by omega⟩
    have zero : (p a).val = 0 := by
      have := first ⟨0,by omega⟩
      simpa using this
    let q := (finRotate k)⁻¹ * p
    have move : ∀ j, (q j).val + 1 = (p j).val ∨ (q j).val+1 = k ∧ (p j).val = 0 := by
      intro j
      have e : finRotate k (q j) = p j := by simp [q]
      have e' := congrArg Fin.val e
      rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hk'] at e'
      by_cases h : (q j).val+1 < k
      · exact Or.inl ((Nat.mod_eq_of_lt h).symm.trans e')
      · rw [show (q j).val+1=k by omega,Nat.mod_self] at e'
        omega
    have mono : StrictMono q := by
      intro i j hij
      have hi : i ≠ a := ne_of_lt (hij.trans_le (last j))
      have hi' : (p i).val ≠ 0 := fun e => hi (p.injective (Fin.ext (e.trans zero.symm)))
      have h1 := move i
      have h2 := move j
      by_cases he : j = a
      · subst j
        omega
      have := increase i j hij (mt (uniq j).mp he)
      omega
    exact inv_mul_eq_one.mp (mono_perm q mono) |>.symm
  · push Not at hw
    have sum : (∑ i, if Y (p i) < X i then (1:ℕ) else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => ite_eq_right (hw i))
    rw [sum,pow_zero]
    exact mono_perm p (fun i j hij => increase i j hij (hw j))

end LinearCycles.Honeycomb
