module

public import LinearCycles.Lift

/-! Unrolling a directed cycle from a crossing, and indexing subsequent
crossings by increasing natural numbers. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb

variable {m n : ℕ}

theorem distinct_move (x : Vertex m) : turn x ≠ cross x := by
  intro h
  have he : x.1.1 = !x.1.1 := congrArg (fun y : Vertex m => y.1.1) h
  cases hx : x.1.1 <;> simp [hx] at he

theorem turn_three (x : Vertex m) : turn (turn (turn x)) = x := by
  rcases x with ⟨u,i⟩
  have hi : ∀ j : Fin 3, j+1+1+1 = j := by decide
  simp [turn,hi]

structure Stream (v : ℕ → Vertex m) (n : ℕ) : Prop where
  long : 4 ≤ n
  step : ∀ t, graph m (v t) (v (t+1))
  period : ∀ t, v (t+n) = v t
  sep : ∀ t k : ℕ, 1 ≤ k → k < n → v (t+k) ≠ v t
  start : v 1 = cross (v 0)

def IsCross (v : ℕ → Vertex m) (t : ℕ) := v (t+1) = cross (v t)

theorem stream_of_cycle (C : Cycle (graph m)) (hh : 4 ≤ C.length) :
    ∃ v : ℕ → Vertex m, Stream v C.length := by
  let n := C.length
  have hp : 0 < n := by unfold n; omega
  let _ : NeZero n := ⟨hp.ne'⟩
  let F := fun t => (⟨t%n,Nat.mod_lt _ hp⟩ : Fin n)
  let v := fun t => C.vertex (F t)
  have hstep : ∀ i, graph m (v i) (v (i+1)) := by
    intro i
    have he : F (i+1) = finRotate n (F i) := by
      rw [finRotate_apply]
      ext
      simp only [F,Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_add_mod]
    unfold v
    rw [he]
    exact C.arc (F i)
  have hper : ∀ i, v (i+n) = v i := by
    intro i
    have he : F (i+n) = F i := by ext; simp [F]
    exact congrArg C.vertex he
  have hsep : ∀ i k, 1 ≤ k → k < n → v (i+k) ≠ v i := by
    intro i k hk hb he
    have h' := congrArg Fin.val (C.vertex.injective he)
    have hm : i+k ≡ i+0 [MOD n] := h'
    have hs : k ≡ 0 [MOD n] := Nat.ModEq.add_left_cancel' i hm
    have hh' : k%n = 0%n := hs
    rw [Nat.mod_eq_of_lt hb,Nat.zero_mod] at hh'
    omega
  have hs : ∃ s, IsCross v s := by
    by_contra! h
    have hv : ∀ i, v (i+1) = turn (v i) := fun i => (hstep i).resolve_right (h i)
    apply hsep 0 3 (by decide) (by unfold n; omega)
    rw [show 0+3 = 0+1+1+1 by rfl,hv,hv,hv,turn_three]
  obtain ⟨s,hs⟩ := hs
  refine ⟨fun i => v (s+i),hh,?_,?_,?_,hs⟩
  · intro t; simpa only [Nat.add_assoc] using hstep (s+t)
  · intro t; simpa only [Nat.add_assoc] using hper (s+t)
  · intro t k hk hb; simpa only [Nat.add_assoc] using hsep (s+t) k hk hb

noncomputable def jump (v : ℕ → Vertex m) (t : ℕ) : ℕ := by
  classical
  exact if IsCross v (t+2) then 2 else 3

noncomputable def time (v : ℕ → Vertex m) : ℕ → ℕ
  | 0 => 0
  | k+1 => time v k + jump v (time v k)

noncomputable def edges (v : ℕ → Vertex m) (k : ℕ) := v (time v k)

theorem jump_bounds (v : ℕ → Vertex m) (t : ℕ) : 2 ≤ jump v t ∧ jump v t ≤ 3 := by
  unfold jump
  split <;> omega

theorem time_gap (v : ℕ → Vertex m) {i j : ℕ} (h : i < j) :
    time v i + 2 ≤ time v j := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.add_le_add_left (jump_bounds v _).1 _
  | succ k _ ih =>
    rw [time]
    omega

namespace Stream
variable {v : ℕ → Vertex m} (H : Stream v n)
include H

theorem after_cross {t : ℕ} (ht : IsCross v t) : v (t+2) = turn (v (t+1)) := by
  apply (H.step (t+1)).resolve_right
  intro he
  apply H.sep t 2 (by decide) (by have := H.long; omega)
  rw [show t+2=t+1+1 by rfl, he,show v (t+1) = _ from ht,cross_twice]

theorem next {t : ℕ} (ht : IsCross v t) :
    IsCross v (t+jump v t) ∧
    (∀ k, 0 < k → k < jump v t → ¬ IsCross v (t+k)) ∧
    ((v (t+jump v t)).1 = (v (t+1)).1) ∧
    (2:ℤ) * jump v t = 5 + bend (v t).2 (v (t+jump v t)).2 := by
  classical
  have h1 := H.after_cross ht
  have hne : ¬ IsCross v (t+1) :=
    fun h => distinct_move (v (t+1)) (h1.symm.trans h)
  have h2 : ∀ i : Fin 3, 2*(2:ℤ) = 5 + bend i (i+1) := by decide
  have h3 : ∀ i : Fin 3, 2*(3:ℤ) = 5 + bend i (i+1+1) := by decide
  unfold jump
  split
  · rename_i h
    refine ⟨h,fun k a b => by rwa [show k=1 by omega],?_,?_⟩
    · rw [h1]; rfl
    · rw [h1,show v (t+1) = _ from ht]
      exact h2 _
  · rename_i h
    have h' : v (t+3) = turn (v (t+2)) := (H.step (t+2)).resolve_right h
    have hc : IsCross v (t+3) := by
      apply (H.step (t+3)).resolve_left
      intro h4
      apply H.sep (t+1) 3 (by decide) (by have := H.long; omega)
      rw [show t+1+3=t+3+1 by omega,h4,h',h1,turn_three]
    refine ⟨hc,?_,?_,?_⟩
    · intro k a b
      rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> assumption
    · rw [h',h1]; rfl
    · rw [h',h1,show v (t+1) = _ from ht]
      exact h3 _

theorem crosses (i : ℕ) : IsCross v (time v i) := by
  induction i with
  | zero => exact H.start
  | succ i ih => exact (H.next ih).1

theorem period_time : ∃ h, time v h = n := by
  have ha : ∀ k, k ≤ time v k := by
    intro k
    induction k with
    | zero => simp [time]
    | succ k ih =>
      rw [time]
      have := jump_bounds v (time v k)
      omega
  have he : ∃ k, n ≤ time v k := ⟨n,ha n⟩
  obtain ⟨k,hk,hm⟩ := Nat.find_spec he |> fun h =>
    (show ∃ k, n ≤ time v k ∧ ∀ i < k, ¬ n ≤ time v i from
      ⟨Nat.find he,h,fun _ h' => Nat.find_min he h'⟩)
  refine ⟨k,?_⟩
  by_contra hne
  cases k with
  | zero => simp [time] at hk hne; omega
  | succ k =>
    have hi := hm k (Nat.lt_succ_self k)
    rw [time] at hk hne
    have hz : IsCross v n := by
      unfold IsCross
      rw [Nat.add_comm,H.period,show v n = v 0 by simpa using H.period 0]
      exact H.start
    apply (H.next (H.crosses k)).2.1 (n-time v k) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : time v k ≤ n)]

end Stream
end LinearCycles.Honeycomb
