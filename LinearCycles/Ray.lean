module

public import LinearCycles.Honeycomb

/-!
Signed crossings on the integer triangular lattice. Horizontal, vertical
and rising diagonal edges suffice. The crossing test uses only integer
comparisons. The ray passes just above y=0 on its positive side.
-/

@[expose] public section
namespace LinearCycles.Honeycomb
abbrev Vec := ℤ × ℤ
namespace Vec

def unit (p : Vec) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1

instance (p : Vec) : Decidable (unit p) := by unfold unit; infer_instance

def up (p : Vec) : ℤ := if 0 < p.2 then 1 else 0

def ray (p q : Vec) : ℤ :=
  if p.2 = 0 ∧ 0 < p.1 ∧ q.2 = 1 then 1
  else if q.2 = 0 ∧ 0 < q.1 ∧ p.2 = 1 then -1 else 0

theorem reverse (p q : Vec) : ray q p = -ray p q := by
  unfold ray
  split_ifs <;> omega

theorem unit.flip {p : Vec} (h : unit p) : unit (-p) := by
  simp only [unit,Prod.fst_neg,Prod.snd_neg] at *
  omega

theorem support (p q : Vec) (hu : unit (q-p)) (hr : ray p q ≠ 0) :
    0 < p.1 ∧ 0 < q.1 := by
  simp only [unit,Prod.fst_sub,Prod.snd_sub] at hu
  unfold ray at hr
  split_ifs at hr <;> omega

theorem potential (p q : Vec) (hu : unit (q-p)) (hp : p ≠ 0) (hq : q ≠ 0)
    (ap : 0 ≤ p.1) (aq : 0 ≤ q.1) : ray p q = up q - up p := by
  have h1 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! h; exact hp (Prod.ext h.1 h.2)
  have h2 : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra! h; exact hq (Prod.ext h.1 h.2)
  simp only [unit,Prod.fst_sub,Prod.snd_sub] at hu
  unfold ray up
  split_ifs <;> omega

/-- If one edge crosses, both its endpoints have positive first
coordinate. The other corners then have nonnegative first coordinate. -/
theorem square (a b c d : Vec)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : unit (b-a)) (hbc : unit (c-b)) (hcd : unit (d-c)) (hda : unit (a-d)) :
    ray a b + ray b c = ray a d + ray d c := by
  have had : unit (d-a) := by simpa using hda.flip
  have hdc : unit (c-d) := by simpa using hcd.flip
  by_cases h : 0 ≤ a.1 ∧ 0 ≤ b.1 ∧ 0 ≤ c.1 ∧ 0 ≤ d.1
  · obtain ⟨h1,h2,h3,h4⟩ := h
    rw [potential a b hab ha hb h1 h2,potential b c hbc hb hc h2 h3,
      potential a d had ha hd h1 h4,potential d c hdc hd hc h4 h3]
    ring
  have s1 := support a b hab
  have s2 := support b c hbc
  have s3 := support a d had
  have s4 := support d c hdc
  simp only [unit,Prod.fst_sub,Prod.snd_sub] at hab hbc hcd hda
  omega

def angle (a b : Vec) := ray a (a+b) + ray (a+b) b

end Vec

/-- The six directions occur cyclically as u0, -u2, u1, -u0, u2, -u1. -/
def dir (b : Bool) (i : Fin 3) : Vec :=
  let a : Vec := if i = 0 then (1,0) else if i = 1 then (0,1) else (-1,-1)
  if b then -a else a

def phase (b : Bool) (i : Fin 3) : ℤ :=
  if b then (if i = 0 then 2 else if i = 1 then 4 else 0)
  else (if i = 0 then 5 else if i = 1 then 1 else 3)

def bend (i j : Fin 3) : ℤ := if i = j then 0 else if j = i+1 then -1 else 1

theorem dir_unit : ∀ b i, Vec.unit (dir b i) := by decide
theorem dir_flip : ∀ b i, dir (!b) i = -dir b i := by decide

theorem bend_formula : ∀ b i j, i ≠ j →
    bend i j = 6 * Vec.angle (dir b i) (dir (!b) j) + phase (!b) j - phase b i := by
  decide

theorem closing_angles : ∀ b i j, i ≠ j →
    |Vec.angle (-(dir b i)) (-(dir (!b) j)) + Vec.angle (dir b i) (dir (!b) j)| ≤ 1 := by
  decide

end LinearCycles.Honeycomb
