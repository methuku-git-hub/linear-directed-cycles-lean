module

public import LinearCycles.FrameRecords
public import LinearCycles.CutScoreBound

/-! The two endpoint marginals of a translated triple have the required
form. A weight depending only on the trajectory commutes with this translation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info Cuts
variable {A : Type} [Fintype A] {L i : ℕ} {d : ℝ}

theorem tilt_translate (X : Digraph V) (P : Law T) (Y : T → ℕ → ℝ) (L : ℕ) (d : ℝ) (i : ℕ) :
    weighted (translated X P) (fun z => Y z.2) L d i = translated X (weighted P Y L d i) := by
  have he : wbar (translated X P) (fun z => Y z.2) L d i = wbar P Y L d i :=
    second_avg _ P (W Y L d i)
  have ext (B C : Law (Aut X × T)) (h : ∀ z, B.mass z = C.mass z) : B = C := by
    cases B; cases C; congr; exact funext h
  apply ext
  intro z
  simp only [weighted,he]
  simp only [translated,tensor,W,mul_assoc,mul_div_assoc]

theorem obs_valid (P : Law A) (F : A → Observation V) (J : Kernel V)
    (h : ∀ x, P.mass x ≠ 0 → J (F x).1 (F x).2.1 ≠ 0)
    (a b y : V) (he : (push P F).mass (a,b,y) ≠ 0) : J a b ≠ 0 := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero he
  split at hx
  next hv => simpa only [hv] using h x hx
  exact False.elim (hx rfl)

theorem frame_snapshot [Nonempty V] (X : Digraph V) (P : Law T) (F U Y : T → V) (J : Kernel V)
    (h : ∀ g : Aut X, ∀ x, P.mass x ≠ 0 → J (g • F x) (g • U x) ≠ 0) :
    Snapshot (push (translated X P) (fun z => (located X F z,located X U z,located X Y z)))
      J (stationary X P F Y) (stationary X P U Y) := by
  have hn : (Fintype.card V:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  refine ⟨obs_valid _ _ _ (fun z hz => h z.1 z.2 (right_ne_zero_of_mul hz)),?_,?_⟩
  · intro a y
    rw [stationary_mass,mul_div_cancel_left₀ _ hn,Law.prob_sum]
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    by_cases he : located X F z = a <;> by_cases hy : located X Y z = y <;> simp [he,hy]
  intro b y
  rw [stationary_mass,mul_div_cancel_left₀ _ hn,Law.prob_sum]
  unfold push
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : located X U z = b <;> by_cases hy : located X Y z = y <;> simp [he,hy]

end LinearCycles.Pieces
end
