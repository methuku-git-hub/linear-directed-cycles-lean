module

public import LinearCycles.Ray

/-! Chord telescoping on the triangular lattice. The two ways to compare
parallel chords use respectively the longer and the shorter chord between
them. Only the former is used at span one. -/

@[expose] public section
namespace LinearCycles.Honeycomb
namespace Vec

def chord (p : ℕ → Vec) (i k : ℕ) := p (i+k) - p i

def vert (p : ℕ → Vec) (i k : ℕ) := ray (chord p i k) (chord p i (k+1))

def upper (p : ℕ → Vec) (i k : ℕ) := vert p i k + ray (chord p i (k+1)) (chord p (i+1) k)

def lower (p : ℕ → Vec) (i k : ℕ) := ray (chord p i (k+1)) (chord p (i+1) k) +
  vert p (i+1) k

def row (p : ℕ → Vec) (n k : ℕ) := ∑ i ∈ Finset.range n, upper p i k

def angles (p : ℕ → Vec) (h : ℕ) :=
  ∑ i ∈ Finset.range h, angle (p (i+1)-p i) (p (i+2)-p (i+1))

variable {p : ℕ → Vec} {h : ℕ}

theorem first (p : ℕ → Vec) (i : ℕ) :
    upper p i 1 = angle (p (i+1)-p i) (p (i+2)-p (i+1)) := by
  unfold upper vert chord angle
  rw [show p (i+1)-p i+(p (i+2)-p (i+1)) = p (i+2)-p i by abel]

theorem row_one (p : ℕ → Vec) (h : ℕ) : row p h 1 = angles p h := by
  simp only [row, first, angles]

theorem slide (p : ℕ → Vec) (n k : ℕ) :
    row p n k - (∑ i ∈ Finset.range n, lower p i k) = vert p 0 k - vert p n k := by
  rw [row,← Finset.sum_sub_distrib,← Finset.sum_range_sub' (fun i => vert p i k) n]
  apply Finset.sum_congr rfl
  intro i _
  unfold upper lower
  ring

theorem square_slide (hu : ∀ i, unit (p (i+1) - p i)) (i k : ℕ)
    (ha : chord p i (k+1) ≠ 0) (hb : chord p i (k+2) ≠ 0)
    (hc : chord p (i+1) (k+1) ≠ 0) (hd : chord p (i+1) k ≠ 0) :
    upper p i (k+1) = lower p i k := by
  unfold upper vert lower
  apply square _ _ _ _ ha hb hc hd
  · unfold chord
    rw [sub_sub_sub_cancel_right]
    exact hu (i+k+1)
  · unfold chord
    rw [show i+1+(k+1) = i+(k+2) by omega,sub_sub_sub_cancel_left]
    simpa using (hu i).flip
  · unfold chord
    rw [sub_sub_sub_cancel_right]
    simpa [Nat.add_assoc] using (hu (i+1+k)).flip
  · unfold chord
    rw [show i+1+k = i+(k+1) by omega,sub_sub_sub_cancel_left]
    exact hu i

/-- Non-closed lift. It suffices to exclude returns through span h+1. -/
theorem strip (hh : 2 ≤ h) (hu : ∀ i, unit (p (i+1) - p i))
    (ht : ∀ i, chord p i h = chord p 0 h)
    (hs : ∀ i k, 1 ≤ k → k ≤ h+1 → chord p i k ≠ 0) : angles p h = 0 := by
  have periodic : ∀ k, chord p h k = chord p 0 k := by
    intro k
    have he := ht k
    unfold chord at *
    rw [Nat.add_comm h k, Nat.zero_add]
    rw [Nat.zero_add] at he
    rw [← sub_eq_zero]
    calc
      _ = p (k+h)-p k-(p h-p 0) := by abel
      _ = 0 := sub_eq_zero.mpr he
  have const : ∀ k, 1 ≤ k → k ≤ h → row p h k = row p h 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k hk ih =>
      intro hh'
      have he : row p h (k+1) = ∑ i ∈ Finset.range h, lower p i k :=
        Finset.sum_congr rfl (fun i _ => square_slide hu i k
          (hs _ _ (by omega) (by omega)) (hs _ _ (by omega) (by omega))
          (hs _ _ (by omega) (by omega)) (hs _ _ (by omega) (by omega)))
      have hv : vert p h k = vert p 0 k := by simp only [vert,periodic]
      have hl := slide p h k
      rw [hv,sub_self] at hl
      exact he.trans ((sub_eq_zero.mp hl).symm.trans (ih (by omega)))
  rw [← row_one,← const h (by omega) le_rfl]
  apply Finset.sum_eq_zero
  intro i _
  unfold upper vert
  rw [ht i,ht (i+1),reverse (chord p 0 h) (chord p i (h+1))]
  ring

/-- The starting point has largest second coordinate and, among ties,
smallest first coordinate. -/
def High (p : ℕ → Vec) : Prop :=
  ∀ i, (p i).2 ≤ (p 0).2 ∧ ((p i).2 = (p 0).2 → (p 0).1 ≤ (p i).1)

theorem high_start (hp : High p) (k : ℕ) : vert p 0 k = 0 := by
  have h1 := hp k
  have h2 := hp (k+1)
  simp only [vert,chord,zero_add,ray,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> omega

theorem high_end (hp : High p) (he : p h = p 0) (i k : ℕ) (hk : i+k+1 = h) :
    ray (chord p i (k+1)) (chord p (i+1) k) = 0 := by
  have h1 := hp i
  have h2 := hp (i+1)
  unfold chord
  rw [show i+(k+1) = h by omega,show i+1+k = h by omega,he]
  simp only [ray,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> omega

theorem triangle_step (hp : High p) (he : p h = p 0)
    (n k : ℕ) (hn : n+k+1 = h) :
    row p (n+1) k = ∑ i ∈ Finset.range n, lower p i k := by
  have hs' := slide p n k
  rw [high_start hp] at hs'
  have hrow : row p (n+1) k = row p n k + upper p n k := Finset.sum_range_succ _ _
  rw [hrow,upper,high_end hp he n k hn]
  linarith

theorem triangle (hh : 3 ≤ h) (hu : ∀ i, unit (p (i+1) - p i)) (hp : High p)
    (he : p h = p 0) (hs : ∀ i k, 1 ≤ k → k < h → chord p i k ≠ 0) :
    row p (h-1) 1 = angle (-(p h - p (h-1))) (-(p 1 - p 0)) := by
  have const : ∀ k, 1 ≤ k → k ≤ h-2 → row p (h-k) k = row p (h-1) 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k hk ih =>
      intro hb
      have h1 := triangle_step hp he (h-(k+1)) k (by omega)
      rw [show h-(k+1)+1 = h-k by omega,ih (by omega)] at h1
      rw [h1]
      exact Finset.sum_congr rfl (fun i _ => square_slide hu i k
        (hs _ _ (by omega) (by omega)) (hs _ _ (by omega) (by omega))
        (hs _ _ (by omega) (by omega)) (hs _ _ (by omega) (by omega)))
  rw [← const (h-2) (by omega) le_rfl,show h-(h-2) = 1+1 by omega,
    triangle_step hp he 1 (h-2) (by omega)]
  simp only [Finset.range_one,Finset.sum_singleton,lower,vert,chord,zero_add,angle]
  rw [show h-2+1 = h-1 by omega,show 1+(h-2) = h-1 by omega, show 1+(h-1) = h by omega,
    he, neg_sub,neg_sub,show p (h-1)-p 0+(p 0-p 1) = p (h-1)-p 1 by abel]

end Vec
end LinearCycles.Honeycomb
