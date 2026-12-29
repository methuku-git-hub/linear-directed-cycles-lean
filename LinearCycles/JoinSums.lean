module

public import LinearCycles.SharedLabel

/-! Sum over the outer arcs of two consecutive turns. Their middle arc is determined by the outer pair. The resulting two factors are controlled separately by the bridge comparison. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {f g : A → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V} {e h k : Arc V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (hF : Frame X r K D τ m T E Z)
  (he : ∀ u j v, P.rejected u j v → T u j v = 0)
  (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)

def arrivals (T : Triple V) (Z : Finset V) (o : V) (f : A → ℝ) (v : V) :=
  ∑ e ∈ Z ×ˢ Z, right (share T Z) e.2 v * beforeJoin P (joint T Z o) T f e v

def departures (T : Triple V) (Z : Finset V) (o : V) (g : A → ℝ) (v : V) :=
  ∑ k ∈ Z ×ˢ Z, left (share T Z) v k.1 * afterJoin P (joint T Z o) T g (k.1,k.1) k v

def middleArc (e k : Arc V) := (e.2,k.1)

theorem joint_total (T : Triple V) (Z : Finset V) (o : V) (f g : A → ℝ) :
    (∑ e ∈ Z ×ˢ Z, ∑ k ∈ Z ×ˢ Z,
      pairedLabel P (joint T Z o) T f g e (middleArc e k) k) =
    ∑ v, arrivals P T Z o f v * departures P T Z o g v / Kernel.mass T o := by
  unfold pairedLabel
  conv_lhs => arg 2; ext e; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [arrivals,departures,Finset.sum_mul_sum]
  simp only [Finset.sum_div]
  refine sum_congr rfl fun e _ => sum_congr rfl fun k _ => ?_
  rw [joint]
  unfold middleArc afterJoin
  dsimp only
  ring

include hF hf
theorem before_nn (e : Arc V) (v : V) :
    0 ≤ beforeJoin P (joint T Z o) T f e v :=
  sum_nonneg fun _ _ => mul_nonneg ((hF.marginals o).nonneg _ _) (bridge_nonneg P hf _ _ _ _)

theorem after_nn (h k : Arc V) (v : V) :
    0 ≤ afterJoin P (joint T Z o) T f h k v :=
  sum_nonneg fun _ _ => mul_nonneg ((hF.marginals o).nonneg _ _) (bridge_nonneg P hf _ _ _ _)

theorem incoming_nn (v : V) : 0 ≤ arrivals P T Z o f v :=
  sum_nonneg fun _ _ => mul_nonneg (hF.right0 _ _) (before_nn P hF hf _ _)

theorem outgoing_nn (v : V) : 0 ≤ departures P T Z o f v :=
  sum_nonneg fun _ _ => mul_nonneg (hF.left0 _ _) (after_nn P hF hf _ _ _)

include he

theorem incoming_bridge (v : V) :
    arrivals P T Z o f v ≤ 16*m * ∑ u, P.measure f u v := by
  rw [arrivals,sum_product,sum_comm,Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum fun u _ => bridge_pair P hF he hf u v)
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [beforeJoin,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [← Finset.mul_sum,← Finset.sum_mul,(hF.marginals o).fst]
  exact le_of_eq (by ring)

theorem outgoing_bridge (v : V) :
    departures P T Z o f v ≤ 16*m * ∑ w, P.measure f v w := by
  rw [departures,sum_product,Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum fun w _ => bridge_pair P hF he hf v w)
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [afterJoin,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum,← Finset.sum_mul,(hF.marginals o).snd]
  exact le_of_eq (by ring)

end LinearCycles.Sampling
end
