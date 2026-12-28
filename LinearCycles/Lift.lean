module

public import LinearCycles.Winding

/-! Lifting a polygon from the finite quotient. We keep both integral
lattice coordinates before changing basis, so no modular division by
three is needed. -/

@[expose] public section
namespace LinearCycles.Honeycomb
variable {m h : ℕ}

def shift (b : Bool) (i : Fin 3) : Vec :=
  let v : Vec := if i = 0 then (0,0) else if i = 1 then (1,0) else (0,1)
  if b then -v else v

def cellMod (m : ℕ) (v : Vec) : Cell m := (v.1,v.2)

def place (b : Bool) (z : Vec) : Vec :=
  (-z.1 - 2*z.2 + (if b then 1 else 0), z.1-z.2)

theorem place_inj {b c : Bool} {v w : Vec} (he : place b v = place c w) :
    b = c ∧ v = w := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  cases b <;> cases c <;> simp [place,Prod.ext_iff] at h1 h2 ⊢ <;> omega

theorem place_step (b : Bool) (z : Vec) (i : Fin 3) :
    place (!b) (z+shift b i) - place b z = dir b i := by
  cases b <;> fin_cases i <;> ext <;> simp [place,shift,dir] <;> omega

theorem cell_step_mod (b : Bool) (z : Cell m) (i : Fin 3) (v : Vec) :
    across (b,z+cellMod m v) i = (!b,z+cellMod m (v+shift b i)) := by
  cases b <;> fin_cases i <;> ext <;> simp [across,cellMod,shift,d] <;> abel

def offset (E : ℕ → Vertex m) (k : ℕ) : Vec :=
  ∑ i ∈ Finset.range k, shift (E i).1.1 (E i).2

def lift (E : ℕ → Vertex m) (k : ℕ) := place (E k).1.1 (offset E k)

def turns (E : ℕ → Vertex m) (h : ℕ) :=
  ∑ i ∈ Finset.range h, bend (E i).2 (E (i+1)).2

/-- E i records the starting node and label of edge i. -/
structure Polygon (E : ℕ → Vertex m) (h : ℕ) : Prop where
  length : 3 ≤ h
  per : ∀ i, E (i+h) = E i
  link : ∀ i, (E (i+1)).1 = across (E i).1 (E i).2
  simple : ∀ i k, 1 ≤ k → k < h → (E (i+k)).1 ≠ (E i).1

namespace Polygon
variable {E : ℕ → Vertex m} (P : Polygon E h)
include P

theorem side (i : ℕ) : (E (i+1)).1.1 = !(E i).1.1 := congrArg Prod.fst (P.link i)

theorem change (i : ℕ) : (E i).2 ≠ (E (i+1)).2 := by
  intro he
  apply P.simple i 2 (by decide) (by have := P.length; omega)
  rw [show i+2 = i+1+1 by rfl,P.link,P.link,← he,across_twice]

theorem coord (i : ℕ) : (E i).1.2 = (E 0).1.2 + cellMod m (offset E i) := by
  induction i with
  | zero => simp [offset,cellMod]
  | succ i ih =>
    rw [P.link,offset,Finset.sum_range_succ]
    change (across ((E i).1.1,(E i).1.2) (E i).2).2 =
      (E 0).1.2 + cellMod m (offset E i + shift (E i).1.1 (E i).2)
    rw [ih,cell_step_mod]

theorem step (i : ℕ) : lift E (i+1) - lift E i = dir (E i).1.1 (E i).2 := by
  simp only [lift,P.side,offset,Finset.sum_range_succ,place_step]

theorem sep (i k : ℕ) (he : (E (i+k)).1 ≠ (E i).1) : Vec.chord (lift E) i k ≠ 0 := by
  intro hz
  have hc := place_inj (sub_eq_zero.mp hz)
  apply he
  exact Prod.ext hc.1 (by rw [P.coord (i+k),P.coord i,hc.2])

theorem slide (i : ℕ) : Vec.chord (lift E) i h = Vec.chord (lift E) 0 h := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hd : lift E (i+h+1) - lift E (i+h) = lift E (i+1) - lift E i := by
      rw [P.step,P.per,P.step]
    rw [← ih]
    unfold Vec.chord
    rw [show i+1+h = i+h+1 by omega,← sub_eq_zero]
    calc
      _ = lift E (i+h+1) - lift E (i+h) - (lift E (i+1) - lift E i) := by abel
      _ = 0 := sub_eq_zero.mpr hd

theorem signed : turns E h = 6 * Vec.angles (lift E) h := by
  let f := fun i => phase (E i).1.1 (E i).2
  have hf : f h = f 0 := by
    have he := P.per 0
    simp only [zero_add] at he
    simp only [f,he]
  have hd := Finset.sum_range_sub f h
  rw [hf,sub_self] at hd
  rw [← add_zero (6 * _),← hd,Vec.angles,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.step,show i+2 = i+1+1 by rfl,P.step (i+1)]
  simp only [f,P.side]
  linarith [bend_formula (E i).1.1 _ _ (P.change i)]

theorem turn_bound : |turns E h| ≤ 6 ∧ (offset E h ≠ 0 → turns E h = 0) := by
  have hu : ∀ i, Vec.unit (lift E (i+1)-lift E i) := fun i => by rw [P.step]; exact dir_unit _ _
  have hs : ∀ i k, 1 ≤ k → k < h → Vec.chord (lift E) i k ≠ 0 :=
    fun i k hk hh => P.sep i k (P.simple i k hk hh)
  have hh := P.length
  by_cases hc : Vec.chord (lift E) 0 h = 0
  · have hp : ∀ i, lift E (i+h) = lift E i := fun i => sub_eq_zero.mp ((P.slide i).trans hc)
    have hb := Vec.closed_bound hh hu hp hs (by
      intro i
      rw [P.step,show i+2 = i+1+1 by rfl,P.step (i+1),P.side]
      exact closing_angles _ _ _ (P.change i))
    have ho : offset E h = 0 := by
      have he := hp 0
      rw [zero_add] at he
      exact (place_inj he).2.trans (by simp [offset])
    simp only [P.signed,ho,ne_eq,not_true_eq_false,false_implies,and_true]
    rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 6)]
    omega
  · have hb := Vec.strip (by omega : 2 ≤ h) hu P.slide (by
      intro i k hk hk'
      rcases lt_trichotomy k h with hlt|rfl|hgt
      · exact hs i k hk hlt
      · rwa [P.slide]
      · rw [show k = h+1 by omega]
        apply P.sep
        rw [show i+(h+1) = i+1+h by omega,P.per]
        exact P.simple i 1 le_rfl (by omega))
    simp [P.signed,hb]

end Polygon
end LinearCycles.Honeycomb
