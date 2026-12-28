module

public import LinearCycles.StationarySlots
public import LinearCycles.RawLetter
public import LinearCycles.ShiftedCost

/-! Translate both observations by the same uniform automorphism. This
realizes the stationary kernel as an identity for all endpoint tests. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Tests Cuts

def translated (X : Digraph V) (P : Law T) := tensor (flat (Aut X)) P

def located (X : Digraph V) (F : T → V) (z : Aut X × T) := z.1 • F z.2

theorem translate_mean (X : Digraph V) (P : Law T) (f : Aut X × T → ℝ) :
    (translated X P).mean f = (flat (Aut X)).mean (fun g => P.mean fun z => f (g,z)) := by
  rw [Law.mean,Fintype.sum_prod_type]
  simp only [translated,tensor,Law.mean,Finset.mul_sum,mul_assoc]

theorem stationary_mass (X : Digraph V) (P : Law T) (F Y : T → V) (a b : V) :
    stationary X P F Y a b = Fintype.card V *
      (translated X P).prob (fun z => located X F z = a ∧ located X Y z = b) := by
  rw [Law.prob,translate_mean]
  rfl

theorem stationary_records [Nonempty V] (X : Digraph V) (P : Law T) (F Y : T → V) :
    Records (translated X P) (located X F) (located X Y) (stationary X P F Y) := by
  intro f
  let Q := translated X P
  have hh (x y : V) :
      Q.prob (fun z => located X F z = x ∧ located X Y z = y) * f x y =
        Q.mean (fun z => if located X F z = x ∧ located X Y z = y then f x y else 0) := by
    unfold Law.prob
    rw [← Law.scale_right]
    exact Q.congr fun z _ => by split <;> simp
  have hn : (Fintype.card V:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have ht (z : Aut X × T) :
      (∑ x, ∑ y, if located X F z = x ∧ located X Y z = y then f x y else 0) =
        f (located X F z) (located X Y z) := by
    simp [ite_and,sum_ite_irrel]
  change probe _ _ = Q.mean _
  unfold probe
  simp only [stationary_mass,mul_assoc,← Finset.mul_sum,mul_div_cancel_left₀ _ hn]
  unfold Q at hh
  simp_rw [hh,← Law.sum,ht]
  rfl

theorem stationary_at {B : Type} [TopologicalSpace B] {s : Set B} {w : B} {Q : B → Law T}
    (h : ∀ z, ContinuousWithinAt (fun q => (Q q).mass z) s w)
    (X : Digraph V) (F Y : T → V) (a b : V) :
    ContinuousWithinAt (fun q => stationary X (Q q) F Y a b) s w := by
  simp only [stationary,Law.prob,Law.mean]
  exact continuousWithinAt_const.mul (Restriction.continuousWithinAt_finsetSum _ fun g _ =>
    continuousWithinAt_const.mul (Restriction.continuousWithinAt_finsetSum _ fun z _ =>
      (h z).mul continuousWithinAt_const))

end LinearCycles.Pieces
end
