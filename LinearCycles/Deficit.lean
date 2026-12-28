module

public import LinearCycles.Examples
public import LinearCycles.Component

/-! The asymptotic missed fraction in the two-generator examples. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Honeycomb Filter
open scoped Classical Topology

theorem longest_vertices {V : Type} [Fintype V] {X : Digraph V} {x y : V}
    {P : SimplePath X x y} (hp : LongestPath P) :
    longestPath X + 1 = P.vertices.length := by
  have hh : P.length ≤ Fintype.card V := (Nat.sub_le _ _).trans P.nodup.length_le_card
  have he : ∃ a b, ∃ Q : SimplePath X a b, Q.length = P.length := ⟨x,y,P,rfl⟩
  have hl : P.length ≤ longestPath X := Nat.le_findGreatest hh he
  obtain ⟨a,b,Q,hQ⟩ := Nat.findGreatest_spec
    (P := fun k => ∃ a b, ∃ Q : SimplePath X a b, Q.length = k) hh he
  have hq : Q.length = longestPath X := hQ
  have h₀ := List.length_pos_iff.mpr P.nonempty
  have hu := hp a b Q
  unfold SimplePath.length at hq hl
  omega

/-- The two unused indices are filled by zero. -/
def missed (m : ℕ) :=
  if h : 2 ≤ m then
    let _ : NeZero m := ⟨by omega⟩
    Fintype.card (Vertex m) - (longestPath (graph m) + 1)
  else 0

theorem missed_bounds (m : ℕ) (hm : 2 ≤ m) :
    m^2-20*m ≤ missed m ∧ missed m ≤ m^2 := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨a,b,P,hP,h⟩ := path_deficit hm
  rw [missed,dite_eq_left hm]
  rw [← longest_vertices hP] at h
  exact h

theorem path_missed_fraction :
    Tendsto (fun m : ℕ => (missed m : ℝ) / (6*(m:ℝ)^2)) atTop (𝓝 (1/6 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (20 / ε)
  refine ⟨max N 2, fun m hm => ?_⟩
  have h₂ : 2 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hl,hu⟩ := missed_bounds m h₂
  have hx : (m : ℝ)^2 ≤ missed m + 20*(m : ℝ) := by
    exact_mod_cast (Nat.sub_le_iff_le_add.mp hl)
  have hy : (missed m : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast hu
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : 20/ε < (m:ℝ) := hN.trans_le (by exact_mod_cast (le_max_left _ _).trans hm)
  have hz := mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hn) hm'
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith [mul_pos hε (sq_pos_of_pos hm')]

end LinearCycles
end
