module

public import LinearCycles.CycleStream

/-! The length identity and simplicity of the projected polygon. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb

variable {m n h : ℕ}

theorem common_label : ∀ i j : Fin 3, i = j ∨ i = j+1 ∨ i+1 = j := by decide

theorem no_revisit {a b : Vertex m} (h : a.1 = b.1) :
    a = b ∨ a = turn b ∨ turn a = b := by
  rcases common_label a.2 b.2 with e|e|e
  · exact Or.inl (Prod.ext h e)
  · exact Or.inr (Or.inl (Prod.ext h e))
  · exact Or.inr (Or.inr (Prod.ext h e))

theorem simple_periodic {α : Type} (f : ℕ → α) (hp : ∀ i, f (i+h) = f i)
    (hinj : ∀ i j, i < j → j < h → f i ≠ f j)
    (i k : ℕ) (hk : 1 ≤ k) (hk' : k < h) : f (i+k) ≠ f i := by
  intro he
  have hb : 0 < h := by omega
  have he' : f ((i+k)%h) = f (i%h) := by rw [periodic_mod f hp,periodic_mod f hp,he]
  rcases lt_trichotomy ((i+k)%h) (i%h) with ha|ha|ha
  · exact hinj _ _ ha (Nat.mod_lt _ hb) he'
  · have hm : i+k ≡ i+0 [MOD h] := ha
    have hz : k%h = 0%h := Nat.ModEq.add_left_cancel' i hm
    rw [Nat.mod_eq_of_lt hk', Nat.zero_mod] at hz
    omega
  · exact hinj _ _ ha (Nat.mod_lt _ hb) he'.symm

namespace Stream
variable {v : ℕ → Vertex m} (H : Stream v n)
include H

theorem edge_link (i : ℕ) :
    (edges v (i+1)).1 = across (edges v i).1 (edges v i).2 := by
  have hc := H.crosses i
  have he := (H.next hc).2.2.1
  unfold IsCross at hc
  rw [hc] at he
  exact he

theorem cycle_shift (hh : time v h = n) (i : ℕ) : time v (i+h) = time v i + n := by
  induction i with
  | zero => simp [time,hh]
  | succ i ih =>
    have hj : jump v (time v i+n) = jump v (time v i) := by
      have he : IsCross v (time v i+n+2) ↔ IsCross v (time v i+2) := by
        unfold IsCross
        rw [show time v i+n+2+1 = time v i+2+1+n by omega,
          show time v i+n+2 = time v i+2+n by omega,H.period,H.period]
      unfold jump
      split_ifs <;> tauto
    rw [Nat.succ_add,time,time,ih,hj]
    omega

theorem edge_period (hh : time v h = n) (i : ℕ) : edges v (i+h) = edges v i := by
  rw [edges,edges,H.cycle_shift hh,H.period]

theorem distinct_heads (hh : time v h = n) (i j : ℕ) (hij : i < j) (hj : j < h) :
    (edges v (i+1)).1 ≠ (edges v (j+1)).1 := by
  have h₁ := H.after_cross (H.crosses i)
  have h₂ := H.after_cross (H.crosses j)
  have a := time_gap v hij
  have b := time_gap v hj
  have hd : ∀ p q, time v i < p → p ≤ time v i+2 → time v j < q → q ≤ time v j+2 →
      v p ≠ v q := by
    intro p q hp hp' hq hq' he
    apply H.sep p (q-p) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : p ≤ q),he]
  intro he
  have hl : (v (time v i + 1)).1 = (v (time v j + 1)).1 :=
    ((H.next (H.crosses i)).2.2.1.symm.trans he).trans (H.next (H.crosses j)).2.2.1
  rcases no_revisit hl with h₃|h₃|h₃
  · exact hd _ _ (by omega) (by omega) (by omega) (by omega) h₃
  · rw [← h₂] at h₃
    exact hd _ _ (by omega) (by omega) (by omega) (by omega) h₃
  · rw [← h₁] at h₃
    exact hd _ _ (by omega) (by omega) (by omega) (by omega) h₃

theorem length_formula (k : ℕ) : (2:ℤ) * time v k = 5*k + turns (edges v) k := by
  induction k with
  | zero => simp [time,turns]
  | succ i ih =>
    unfold turns at *
    rw [Finset.sum_range_succ, time, Nat.cast_add,Nat.cast_succ]
    have he : (2:ℤ) * jump v (time v i) = 5 + bend (edges v i).2 (edges v (i+1)).2 :=
      (H.next (H.crosses i)).2.2.2
    linarith

theorem project (hl : 7 ≤ n) (hh : time v h = n) :
    Polygon (edges v) h ∧ 2*(n:ℤ) = 5*h + turns (edges v) h := by
  have hi : 3 ≤ h := by
    have hm : ∀ i, time v i ≤ 3*i := by
      intro i
      induction i with
      | zero => simp [time]
      | succ i ih =>
        rw [time]
        have := jump_bounds v (time v i)
        omega
    have := hm h
    omega
  have hp := H.edge_period hh
  refine ⟨⟨hi,hp,H.edge_link,?_⟩,by rw [← H.length_formula,hh]⟩
  intro i k hk hk'
  have he := simple_periodic (h := h) (fun j => (edges v (j+1)).1)
    (fun j => by rw [show j+h+1=j+1+h by omega,hp]) (H.distinct_heads hh)
    (i+h-1) k hk hk'
  simpa only [show i+h-1+k+1=i+k+h by omega,show i+h-1+1=i+h by omega,hp] using he

end Stream

theorem projection {C : Cycle (graph m)} (hl : 7 ≤ C.length) :
    ∃ (E : ℕ → Vertex m) (h : ℕ), Polygon E h ∧ 2*(C.length:ℤ) = 5*h + turns E h := by
  obtain ⟨v,H⟩ := stream_of_cycle C (by omega)
  obtain ⟨h,hh⟩ := H.period_time
  exact ⟨edges v,h,H.project hl hh⟩

end LinearCycles.Honeycomb
