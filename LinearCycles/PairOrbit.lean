module

public import LinearCycles.FrameRecords
public import LinearCycles.WalkPosition

/-! Exchange the order of sampling the frame and the trajectory. An
observed pair can then be read in the initial frame of its own subword. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Tests
variable {A B : Type} [Fintype A] [Fintype B]

theorem exchange (P : Law A) (Q : Law B) (F : A → B → ℝ) :
    P.mean (fun a => Q.mean (F a)) = Q.mean (fun b => P.mean fun a => F a b) := by
  simp only [Law.mean,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem exchange_prob (P : Law A) (Q : Law B) (F : A → B → Prop) :
    P.mean (fun a => Q.prob (F a)) = Q.mean (fun b => P.prob fun a => F a b) :=
  exchange P Q fun a b => if F a b then 1 else 0

def orbitPair (X : Digraph V) (u v a b : V) :=
  Fintype.card V * (flat (Aut X)).prob (fun g => g • u = a ∧ g • v = b)

theorem pair_nonneg (X : Digraph V) (u v a b : V) : 0 ≤ orbitPair X u v a b :=
  mul_nonneg (Nat.cast_nonneg _) ((flat _).prob_range _).1

theorem pair_invariant (g : Aut X) (u v a b : V) :
    orbitPair X (g • u) (g • v) a b = orbitPair X u v a b := by
  unfold orbitPair
  congr 1
  rw [Law.prob_sum,Law.prob_sum]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => by simp [mul_smul,flat])

theorem pair_average (X : Digraph V) (P : Law A) (F Y : A → V) (a b : V) :
    stationary X P F Y a b = P.mean fun z => orbitPair X (F z) (Y z) a b := by
  unfold stationary orbitPair
  rw [P.scale]
  exact congrArg ((Fintype.card V:ℝ) * ·) (exchange_prob (flat (Aut X)) P
    (fun g z => g • F z = a ∧ g • Y z = b))

theorem pair_row (ht : VertexTransitive X) (u v a : V) : ∑ b, orbitPair X u v a b = 1 := by
  have he := stationary_row ht (Law.point u) (fun _ => u) (fun _ => v) a
  simp only [pair_average,Law.mean_const] at he
  exact he

theorem root_uniform (ht : VertexTransitive X) (u a : V) :
    Fintype.card V * (flat (Aut X)).prob (fun g => g • u = a) = 1 := by
  have he := pair_row ht u u a
  unfold orbitPair Law.prob at he
  rw [← Finset.mul_sum,← Law.sum] at he
  refine Eq.trans ?_ he
  congr 1
  unfold Law.prob
  apply Law.congr
  intro g _
  by_cases h : g • u = a <;> simp [h]

theorem segment_orbit (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ)
    (P : Law (Fin R → Letters X p)) {i j : ℕ} (hi : i ≤ j) (a b : V) :
    stationary X P (fun z => position ht e i (List.ofFn z))
      (fun z => position ht e j (List.ofFn z)) a b =
      P.mean fun z => orbitPair X e (endpoint ht e (part (List.ofFn z) i j)) a b := by
  rw [pair_average]
  refine P.congr fun z _ => ?_
  rw [position_eq ht e _ hi]
  exact pair_invariant (frame ht e ((List.ofFn z).take i)) _ _ _ _

end LinearCycles.Pieces
end
