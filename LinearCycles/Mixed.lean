module

public import LinearCycles.Distribution

/-! Every nontrivial cut has an exceptional center or a mixed vertex.
All definitions of crossing weights include both orientations. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z : Finset V}

def crossing (S : Finset V) (W : Kernel V) (i j : V) : ℝ :=
  if (i ∈ S ↔ j ∈ S) then 0 else W i j

def cost (S Z : Finset V) (W : Kernel V) :=
  ∑ i ∈ Z, ∑ j ∈ Z, crossing S W i j

def Mixed (K : Kernel V) (Z : Finset V) (B : ℝ) (S : Finset V) (v : V) : Prop :=
  1/10 ≤ score K Z B v S ∧ score K Z B v S ≤ 9/10

theorem crossing_pos (h : Pruned X K τ T R) (hs : τ ≤ 1/4) (S : Finset V) (e i j : V) :
    0 ≤ crossing S (arcWeight T Z e) i j := by
  unfold crossing
  split
  · exact le_rfl
  exact weight_nonnegative h hs e i j

theorem mixed_or_cost (hc : Connected X) (ht : VertexTransitive X)
    (c : Centers K D τ B T R X Z) (h : Pruned X (Q K) τ T R)
    (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6)
    (hvar : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4)
    (e : V) {S : Finset V} (hS : S ⊆ Z) (hi : S.Nonempty) (hj : (Z \ S).Nonempty) :
    (∃ v, Mixed K Z B S v) ∨ B/1000 ≤ cost S Z (arcWeight T Z e) := by
  by_contra! hn
  obtain ⟨hm,hcst⟩ := hn
  have hbit (i : V) (hi : i ∈ Z) :
      |(if i ∈ S then 1 else 0) - score K Z B i S| ≤ 1/20 := by
    apply score_separates ht c h hk hb hp hs e hS
    have hu : ∑ j ∈ Z, crossing S (arcWeight T Z e) i j ≤ cost S Z (arcWeight T Z e) :=
      single_le_sum (f := fun a => ∑ j ∈ Z, crossing S (arcWeight T Z e) a j)
        (fun a _ => sum_nonneg fun b _ => crossing_pos h (by linarith) S e a b) hi
    exact hu.trans hcst.le
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hstart := (abs_le.mp (hbit i (hS hi))).2
  have hend := (abs_le.mp (hbit j hj)).1
  rw [ite_eq_left hi] at hstart
  rw [ite_eq_right hj'] at hend
  have prop (w : V) (hw : Reachable X i w) : 9/10 < score K Z B w S := by
    induction hw with
    | refl => linarith
    | @tail a b _ he ih =>
      have ha := (abs_le.mp (score_adj c hk hb hp hs hvar he hS)).2
      exact lt_of_not_ge fun hn => hm b ⟨by linarith,hn⟩
  linarith [prop j ((vertexTransitive_connected_iff_stronglyConnected ht).mp hc i j)]

theorem minority (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R)
    (hb : 0 < B) (hp : 0 < τ) (hs : τ ≤ 1/10^6) (e : V) (S : Finset V) :
    ∃ d : V → Prop,
      (∑ a, ∑ j ∈ colors S (¬ d a) Z, follows T Z e a j) ≤
        4 * cost S Z (arcWeight T Z e) := by
  have hs' : τ ≤ 1/4 := by linarith
  choose d hd using fun a => majority Z S (precedes T Z e a)
    (preceding_law ht c h hb hp hs' e a)
  have he (i j : V) : ∑ a, assigned T Z S e d a i j ≤ 4*crossing S (arcWeight T Z e) i j := by
    rw [crossing]
    split
    next hh =>
      rw [mul_zero]
      exact le_of_eq (sum_eq_zero fun a _ => by
        have hn : ¬(i ∈ colors S (d a) Z ∧ j ∈ colors S (¬ d a) Z) := by
          simp only [colors,mem_filter]; tauto
        exact ite_eq_right hn)
    exact assigns_budget h hs' e S d hd i j
  refine ⟨d,?_⟩
  simp_rw [← assigns e S d hd]
  rw [sum_comm,cost,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun j _ => he i j

end LinearCycles.Kernel
end
