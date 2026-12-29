module

public import LinearCycles.ReturnLower

/-! On either side of a distinguished constituent keep the level constant. Every crossing of a fixed vertex after positive progress or before full progress is charged. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V : Type} {m : ℕ} {i j : Fin m} {a b k r d : ℕ} {v : V} {δ x y : ℝ}
namespace Returns

namespace Labels
variable {L : Labels V m} {P M Q F : V → Counts} {A : Levels V}

structure Center (L : Labels V m) (δ : ℝ) (i : Fin m) (k r d : ℕ)
    (M : V → Counts) (A : Levels V) : Prop where
  visit : ∀ v a, A v a → L.Visit δ i (· = k) v (M v).seen
  bounded : ∀ v a, A v a → a ≤ r
  repeat_le : ∀ v a b, A v a → A v b → b ≤ a + d
  long : ∀ v, 1 ≤ (M v).wide
  front : ∀ v a, A v a → 0 < a → (M v).seen ≤ (M v).front
  back : ∀ v a, A v a → a < r → (M v).seen ≤ (M v).back

def band (L : Labels V m) (δ : ℝ) (i : Fin m) (k r : ℕ)
    (P Q : V → Counts) (A : Levels V) : Levels V := fun v a =>
  (a = 0 ∧ L.Visit δ i (· < k) v (P v).seen) ∨ A v a ∨
    (a = r ∧ L.Visit δ i (k < ·) v (Q v).seen)

structure Certified (L : Labels V m) (δ : ℝ) (i : Fin m) (r d : ℕ)
    (F : V → Counts) (A : Levels V) : Prop where
  visit : ∀ v a, A v a → L.Visit δ i (fun _ => True) v (F v).seen
  bounded : ∀ v a, A v a → a ≤ r
  front : ∀ v a, A v a → 0 < a → ∀ j, L.fixed j v → δ ≤ (F v).front
  back : ∀ v a, A v a → a < r → ∀ j, L.fixed j v → δ ≤ (F v).back
  closed : ∀ v a b, A v a → A v b → a + d < b → δ^2 ≤ (F v).cost

def total (P M Q : V → Counts) (v : V) := (P v).add ((M v).add (Q v))

variable (h : L.Center δ i k r d M A)
include h

theorem Center.closed (hδ : 0 ≤ δ) (ha : L.band δ i k r P Q A v a)
    (hb : L.band δ i k r P Q A v b) (hle : a + d < b) :
    δ^2 ≤ (total P M Q v).cost := by
  rcases ha with ⟨rfl,hp⟩|ha|⟨rfl,hq⟩
  · rcases hb with ⟨rfl,_⟩|hb|⟨rfl,hq⟩
    · omega
    · obtain ⟨hl,hr⟩ := hp.both (h.visit _ _ hb) (by intros; omega)
      exact Counts.charged hδ hl ((hr.trans (h.front _ _ hb (by omega))).trans
        ((M v).left_front (Q v))) (Counts.from_right _ _)
    obtain ⟨hl,hr⟩ := hp.both hq (by intros; omega)
    exact Counts.charged hδ hl hr (Counts.bypass _ _ _ (h.long v))
  · rcases hb with ⟨rfl,_⟩|hb|⟨rfl,hq⟩
    · omega
    · exact (not_lt_of_ge (h.repeat_le _ _ _ ha hb) hle).elim
    obtain ⟨hl,hr⟩ := (h.visit _ _ ha).both hq (by intros; omega)
    exact Counts.charged hδ (hl.trans (h.back _ _ ha (by omega))) hr
      ((Counts.from_left _ _).trans ((P v).right_cost _))
  rcases hb with ⟨rfl,_⟩|hb|⟨rfl,_⟩
  · omega
  · have := h.bounded _ _ hb
    omega
  omega

theorem Center.certify (hδ : 0 ≤ δ) (P Q : V → Counts) :
    L.Certified δ i r d (total P M Q) (L.band δ i k r P Q A) := by
  refine ⟨?_,?_,?_,?_,fun _ _ _ => h.closed hδ⟩
  · intro v a ha
    rcases ha with ⟨_,hp⟩|ha|⟨_,hq⟩
    · exact hp.mono (fun _ _ => trivial) (Counts.left_seen _ _)
    · exact (h.visit _ _ ha).mono (fun _ _ => trivial)
        (((M v).left_seen (Q v)).trans ((P v).right_seen _))
    exact hq.mono (fun _ _ => trivial) (((M v).right_seen (Q v)).trans ((P v).right_seen _))
  · intro v a ha
    rcases ha with ⟨rfl,_⟩|ha|⟨rfl,_⟩
    · exact Nat.zero_le _
    · exact h.bounded _ _ ha
    exact le_rfl
  · intro v a ha hpos j hj
    refine le_trans ?_ ((P v).right_front ((M v).add (Q v)))
    rcases ha with ⟨rfl,_⟩|ha|⟨_,hq⟩
    · omega
    · exact ((h.visit _ _ ha).paid _ hj).trans
        ((h.front _ _ ha hpos).trans ((M v).left_front (Q v)))
    exact (hq.paid _ hj).trans ((M v).wide_front _ (h.long v))
  intro v a ha hlt j hj
  unfold total
  rw [← Counts.assoc]
  refine le_trans ?_ (((P v).add (M v)).left_back (Q v))
  rcases ha with ⟨_,hp⟩|ha|⟨rfl,_⟩
  · exact (hp.paid _ hj).trans ((P v).wide_back _ (h.long v))
  · exact ((h.visit _ _ ha).paid _ hj).trans
      ((h.back _ _ ha hlt).trans ((P v).right_back (M v)))
  omega

end Labels

end Returns
end LinearCycles.Sampling
end
