module

public import LinearCycles.Trimming

/-!
Marked cyclic walks. Counts are cumulative, so holds can be marked too.
At a repeated vertex the cumulative count can change by at most b. This
lets us charge a lost block of marks at every internal junction of a
retained path, even without recovering an ordering of its edge indices.
-/

@[expose] public section
namespace LinearCycles
open DirectedCycles

variable {V : Type*} {D : Digraph V} {m : ℕ}

structure MarkedWalk (D : Digraph V) where
  len : ℕ
  pos : ℕ → V
  count : ℕ → ℕ
  start : count 0 = 0
  step : ∀ k, k < len → D (pos k) (pos (k+1)) ∨ pos k = pos (k+1)
  grows : ∀ k, k < len → count k ≤ count (k+1) ∧ count (k+1) ≤ count k + 1

namespace MarkedWalk
variable (w : MarkedWalk D)

def support : Set V := {v | ∃ k ≤ w.len, w.pos k = v}
def used : Digraph V := fun u v => D u v ∧
  ∃ k < w.len, w.pos k = u ∧ w.pos (k+1) = v

theorem piece : ∃ l, Piece w.used w.support (w.pos 0) (w.pos w.len) l := by
  have reach : ∀ k ≤ w.len, Reachable w.used (w.pos 0) (w.pos k) := by
    intro k hk
    induction k with
    | zero => exact .refl
    | succ k ih =>
      have h := ih (by omega)
      rcases w.step k hk with a | e
      · exact .tail h ⟨a,k,hk,rfl,rfl⟩
      · rwa [← e]
  have inside : ∀ (t : List V) (u : V), u ∈ w.support → (u::t).IsChain w.used →
      ∀ v ∈ u::t, v ∈ w.support := by
    intro t
    induction t with
    | nil => intro u hu _ v hv; simpa [List.mem_singleton.mp hv] using hu
    | cons a t ih =>
      intro u hu hc v hv
      rw [List.isChain_cons_cons] at hc
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      obtain ⟨k,hk,_,h⟩ := hc.1.2
      exact ih a ⟨k+1,hk,h⟩ hc.2 v hv
  obtain ⟨p⟩ := simplePath_of_reachable (reach w.len le_rfl)
  refine ⟨p.vertices,p.nodup,p.head,p.last,p.chain,?_⟩
  obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp p.head
  have hc := p.chain
  rw [he] at hc ⊢
  exact inside _ _ ⟨0,Nat.zero_le _,rfl⟩ hc

def total := w.count w.len

structure Good (before after : Set V) (b : ℕ) : Prop where
  initial : ∀ i ≤ w.len, w.pos i ∈ before → w.count i = 0
  terminal : ∀ i ≤ w.len, w.pos i ∈ after → w.count i = w.total
  closed : ∀ i j, i ≤ j → j ≤ w.len → w.pos i = w.pos j → w.count j ≤ w.count i + b

theorem contribution {before after : Set V} {b : ℕ} (h : w.Good before after b)
    {x y : V} (hx : x ∈ before) (hy : y ∈ after) (hne : x ≠ y)
    {l : List V} (p : Piece w.used w.support x y l) :
    w.total + b ≤ (b+1)*l.dropLast.length := by
  have bound : ∀ (t : List V) (u : V), (u::t).IsChain w.used →
      (u::t).getLast? = some y →
      ∀ k ≤ w.len, w.pos k = u → w.total ≤ w.count k + (b+1)*t.length := by
    intro t
    induction t with
    | nil =>
      intro u _ hl k hk he
      have huy : u = y := by simpa using hl
      simp [h.terminal k hk (by rwa [he,huy])]
    | cons a t ih =>
      intro u hc hl k hk he
      rw [List.isChain_cons_cons] at hc
      obtain ⟨j,hj,hju,hja⟩ := hc.1.2
      have hjk : w.count j ≤ w.count k + b := by
        rcases le_total k j with hkj | hjk
        · exact h.closed k j hkj hj.le (he.trans hju.symm)
        have hm : w.count j ≤ w.count k := by
          clear he
          induction k, hjk using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih => exact (ih (by omega)).trans (w.grows k hk).1
        omega
      have hih := ih a hc.2 (by simpa using hl) (j+1) hj hja
      have hg := (w.grows j hj).2
      rw [List.length_cons, Nat.mul_succ]
      omega
  obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp p.head
  have hl := p.last
  have hc := p.chain
  rw [he] at hc hl ⊢
  cases t with
  | nil => exact (hne (by simpa using hl)).elim
  | cons a t =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨j,hj,hjx,hja⟩ := hc.1.2
    have hzero := h.initial j hj.le (by rwa [hjx])
    have hg := (w.grows j hj).2
    have hi := bound t a hc.2 (by simpa using hl) (j+1) hj hja
    simp only [List.length_dropLast, List.length_cons, Nat.add_sub_cancel, Nat.mul_succ]
    omega

end MarkedWalk

/-- All the lower bounds hold on one and the same simple cycle. -/
theorem trim_marked (hm : 4 ≤ m) (W : Fin m → MarkedWalk D)
    (joins : ∀ i, (W i).pos (W i).len = (W (finRotate m i)).pos 0)
    (sep : Separated (fun i => (W i).support)) :
    ∃ (C : Cycle D) (k : Fin m → ℕ),
      C.length = ∑ i, k i ∧ m ≤ C.length ∧ (∀ i, 1 ≤ k i) ∧
      ∀ i b, (W i).Good (W ((finRotate m).symm i)).support
        (W (finRotate m i)).support b → (W i).total + b ≤ (b+1)*k i := by
  have init : ∀ i, ∃ l, Piece (W i).used (W i).support ((W i).pos 0)
      ((W (finRotate m i)).pos 0) l := by
    intro i
    rw [← joins i]
    exact (W i).piece
  choose l h using init
  obtain ⟨C,x,t,hp,hne,hl,hm',_⟩ := trim hm D (fun i => (W i).used)
    _ (fun _ _ _ h => h.1) sep ⟨_,l,h⟩
  refine ⟨C,fun i => (t i).dropLast.length,hl,hm',?_,?_⟩
  · intro i
    exact List.length_pos_iff.mpr ((hp i).path.dropLast_nonempty (hne i))
  · intro i b hg
    apply (W i).contribution hg _ (hp _).start (hne i) (hp i)
    simpa only [Equiv.apply_symm_apply] using (hp ((finRotate m).symm i)).finish

/-- Finite form of the last estimate. Both parameters γ and b precede
the scale R and the graph order. The set I omits turns with defects. -/
theorem retain_fraction [Fintype V] (γ : ℝ) (b : ℕ)
    (hm : 4 ≤ m) (W : Fin m → MarkedWalk D)
    (joins : ∀ i, (W i).pos (W i).len = (W (finRotate m i)).pos 0)
    (sep : Separated (fun i => (W i).support))
    (R : ℕ) (hR : 16 ≤ R) (I : Finset (Fin m))
    (size : γ * Fintype.card V ≤ 4 * (I.card : ℝ) * R)
    (good : ∀ i ∈ I, (W i).Good (W ((finRotate m).symm i)).support
        (W (finRotate m i)).support b)
    (marks : ∀ i ∈ I, R ≤ 4 * ((W i).total + 2)) :
    ∃ C : Cycle D, γ / (32 * (b + 1 : ℝ)) * Fintype.card V ≤ C.length := by
  obtain ⟨C,k,hl,_,_,hk⟩ := trim_marked hm W joins sep
  have h : I.card * R ≤ 8 * (b+1) * C.length := by
    rw [hl, ← smul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    apply le_trans (b := ∑ i ∈ I, 8 * (b+1) * k i)
    · apply Finset.sum_le_sum
      intro i hi
      have hx := hk i b (good i hi)
      have hy := marks i hi
      rw [mul_assoc]
      omega
    · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hr : (I.card : ℝ) * R ≤ 8 * (b+1 : ℝ) * C.length := by exact_mod_cast h
  refine ⟨C,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end LinearCycles
