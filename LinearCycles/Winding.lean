module

public import LinearCycles.Chords

/-! The signed turn bound for integer lifts, with explicit handling of
cyclic reindexing and the choice of an extremal vertex. -/

@[expose] public section
namespace LinearCycles.Honeycomb

theorem sum_shift {G : Type} [AddCommGroup G] {h : ℕ} (f : ℕ → G)
    (hf : ∀ i, f (i+h) = f i) (s : ℕ) :
    ∑ i ∈ Finset.range h, f (s+i) = ∑ i ∈ Finset.range h, f i := by
  have he : ∑ i ∈ Finset.range (s+h), f i = ∑ i ∈ Finset.range (h+s), f i := by
    rw [Nat.add_comm s]
  rw [Finset.sum_range_add,Finset.sum_range_add] at he
  have hs : (∑ x ∈ Finset.range s, f (h+x)) = ∑ x ∈ Finset.range s, f x :=
    Finset.sum_congr rfl (fun x _ => by rw [Nat.add_comm h,hf])
  rw [hs,add_comm (∑ x ∈ Finset.range h, f x)] at he
  exact add_left_cancel he

theorem periodic_mod {G : Type} {h : ℕ} (f : ℕ → G) (hf : ∀ i, f (i+h) = f i) (i : ℕ) :
    f (i%h) = f i := by
  have h1 : ∀ k, f (i%h+h*k) = f (i%h) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,hf,ih]
  simpa only [Nat.mod_add_div] using (h1 (i/h)).symm

namespace Vec
variable {p : ℕ → Vec} {h : ℕ}

theorem high_shift (hh : 0 < h) (hp : ∀ i, p (i+h) = p i) :
    ∃ s, High (fun i => p (s+i)) := by
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.range h)
    (fun i => (p i).2) (Finset.nonempty_range_iff.mpr hh.ne')
  let T := (Finset.range h).filter (fun i => (p i).2 = (p k).2)
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image T (fun i => (p i).1)
    ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  have hsy := (Finset.mem_filter.mp hs).2
  refine ⟨s,?_⟩
  intro i
  simp only [Nat.add_zero]
  rw [← periodic_mod p hp (s+i)]
  have hi := Finset.mem_range.mpr (Nat.mod_lt (s+i) hh)
  refine ⟨(hmax _ hi).trans_eq hsy.symm,?_⟩
  exact fun he => hmin _ (Finset.mem_filter.mpr ⟨hi,he.trans hsy⟩)

theorem closed_bound (hh : 3 ≤ h) (hu : ∀ i, unit (p (i+1) - p i))
    (hp : ∀ i, p (i+h) = p i) (hs : ∀ i k, 1 ≤ k → k < h → chord p i k ≠ 0)
    (hc : ∀ i, |angle (-(p (i+1)-p i)) (-(p (i+2)-p (i+1))) +
      angle (p (i+1)-p i) (p (i+2)-p (i+1))| ≤ 1) : |angles p h| ≤ 1 := by
  obtain ⟨s,hq⟩ := high_shift (by omega : 0 < h) hp
  let q := fun i => p (s+i)
  have hqp : ∀ i, q (i+h) = q i := fun i => by simp only [q,← Nat.add_assoc,hp]
  have he : q h = q 0 := by simpa using hqp 0
  have ht := triangle (p := q) hh (fun i => by simpa only [q,Nat.add_assoc] using hu (s+i))
    hq he (by
      intro i k hk hk'
      simpa only [chord,q,Nat.add_assoc] using hs (s+i) k hk hk')
  let f := fun i => angle (p (i+1)-p i) (p (i+2)-p (i+1))
  have hf : ∀ i, f (i+h) = f i := by
    intro i
    simp only [f,show i+h+1 = i+1+h by omega,show i+h+2 = i+2+h by omega,hp]
  have eq : angles p h = row q (h-1) 1 + upper q (h-1) 1 := by
    rw [← show row q h 1 = row q (h-1) 1 + upper q (h-1) 1 by
      have a := Finset.sum_range_succ (fun i => upper q i 1) (h-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at a
      exact a, row_one]
    simpa only [angles,q,f,Nat.add_assoc] using (sum_shift f hf s).symm
  rw [eq,ht,first,show h-1+1 = h by omega,show h-1+2 = 1+h by omega,hqp 1]
  have hb : |angle (-(q (h-1+1)-q (h-1))) (-(q (h-1+2)-q (h-1+1))) +
      angle (q (h-1+1)-q (h-1)) (q (h-1+2)-q (h-1+1))| ≤ 1 := by
    simpa only [q,Nat.add_assoc] using hc (s+(h-1))
  rw [show h-1+1 = h by omega,show h-1+2 = 1+h by omega,hqp 1,he] at hb
  rwa [he]

end Vec
end LinearCycles.Honeycomb
