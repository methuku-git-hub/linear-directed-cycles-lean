module

public import LinearCycles.TerminalWord
public import LinearCycles.TagAtoms

/-! Every proper subword of a terminal word survives all of its own
tests. Its observed retained endpoint has strictly positive mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {x : List A} {i j : ℕ}

omit [Fintype V] in
theorem proper_weight (hx : D.pre D.test x ≠ 0) (hi : i ≤ j) (hj : j ≤ x.length)
    (hk : j-i < x.length) : weight D.test (part x i j) ≠ 0 := by
  rw [weight_part D.test x hi hj]
  refine prod_ne_zero_iff.mpr fun k hm => ?_
  have hu : k ∈ (inside 0 x.length).erase (0,x.length) := by
    simp only [mem_erase,mem_inside,Ne,Prod.ext_iff] at *
    omega
  exact fun he => left_ne_zero_of_mul hx (prod_eq_zero hu he)

omit [Fintype V] in
theorem raw_letters {z : Fin n → A} (hz : (raw D.law n).mass z ≠ 0) :
    ∀ a ∈ List.ofFn z, D.law.mass a ≠ 0 := by
  intro a ha
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
  exact fun he => hz (prod_eq_zero (mem_univ k) he)

omit [Fintype V] in
theorem part_letters (h : ∀ a ∈ x, D.law.mass a ≠ 0) (i j : ℕ) :
    ∀ a ∈ part x i j, D.law.mass a ≠ 0 :=
  fun a ha => h a (List.mem_of_mem_take (List.mem_of_mem_drop ha))

omit [Fintype V] in
theorem entry_pos (h : ∀ a ∈ x, D.law.mass a ≠ 0) (hx : weight D.test x ≠ 0) :
    0 < D.entry x.length (D.last x) := by
  let z := fun k : Fin x.length => x.get k
  have hz : List.ofFn z = x := List.ofFn_get _
  have hv : 0 < (raw D.law x.length).mass z :=
    prod_pos (s := univ) fun k _ => (D.law.nonneg _).lt_of_ne (h _ (List.get_mem x k)).symm
  unfold entry avg Law.mean
  apply lt_of_lt_of_le _ (single_le_sum (fun y _ => ?_) (mem_univ z))
  · dsimp only
    rw [hz,atEnd,ite_eq_left rfl]
    exact mul_pos hv ((weight_mem D.test_unit x).1.lt_of_ne hx.symm)
  · apply mul_nonneg ((raw _ _).nonneg _)
    dsimp only [atEnd]
    split
    · exact (weight_mem D.test_unit _).1
    exact le_rfl

omit [Fintype V] in
theorem terminal_part (hn : 0 < n) (hd : 0 < D.removed n) {z : Fin n → A}
    (hz : (D.terminalLaw n).mass z ≠ 0) (hi : i ≤ j) (hj : j ≤ n) (hk : j-i < n) :
    let y := part (List.ofFn z) i j
    weight D.test y ≠ 0 ∧ 0 < D.entry (j-i) (D.last y) := by
  obtain ⟨hr,hs⟩ := D.terminal_raw hn hd hz
  have he : j ≤ (List.ofFn z).length := by simpa using hj
  have ht := D.proper_weight hs hi he (by simpa using hk)
  have hp := D.entry_pos (D.part_letters (D.raw_letters hr) i j) ht
  rw [part_length _ _ he] at hp
  exact ⟨ht,hp⟩

end LinearCycles.Intervals.Model
end
