module

public import LinearCycles.PairRisk
public import LinearCycles.ResidualMean

/-! Bound the total expected overlap of the reservation sets of distinct arcs. An absent arc has no flags. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}
variable (Z : Finset V) (W : Kernel V) (T : Triple V) (F : A → V → ℝ) (d : ℝ)
  (H : Arc V → Choice X → Finset V)

def flags (b : Arc V) (v : V) (x : Draw X A) : ℝ :=
  if v ∈ H b (choices x b) then 1 else 0

omit [Fintype V] [Fintype A] in
theorem flags_nn (b : Arc V) (v : V) (x : Draw X A) : 0 ≤ flags H b v x := by
  unfold flags; split <;> norm_num

omit [Fintype V] [Fintype A] in
theorem flags_dep (b : Arc V) (v : V) :
    Depends (Ω := Outcome X A) {.inl b} (flags H b v) := by
  intro x y h
  simp only [flags,choices,h (.inl b) (mem_singleton_self _)]
  rfl

theorem flags_mean (b : Arc V) (v : V) :
    (independent (sample P a)).mean (flags H b v) =
      (arcLaw X a b).prob (fun u => v ∈ H b u) :=
  by
    refine (arc_mean P a b (fun u => if v ∈ H b u then 1 else 0)).trans ?_
    exact Law.congr _ fun u _ => by by_cases h : v ∈ H b u <;> simp [h]

theorem flags_total (_hL : 0 ≤ L) (hz : ∀ b, H b none = ∅)
    (hc : ∀ b u, ((H b u).card:ℝ) ≤ L) (b : Arc V) :
    ∑ v, through (fun i => {i}) (fun i => (independent (sample P a)).mean (flags H i v)) b ≤
      activity p J b * L := by
  simp only [point_through,flags_mean,Law.prob]
  rw [← Law.sum,← activity_mean a X,← Law.scale_right]
  apply Law.mono
  rintro (_|⟨j,u,g⟩)
  · simp [hz,color]
  rw [ite_eq_left (show ∃ i, color X i b (some (j,u,g)) from ⟨j,u,g,rfl⟩),one_mul]
  have he (S : Finset V) (v : V) :
      @ite ℝ (v ∈ S) (Classical.propDecidable _) 1 0 = if v ∈ S then 1 else 0 := by
    by_cases h : v ∈ S <;> simp [h]
  simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact hc _ _

theorem flags_risk {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hz : ∀ b, H b none = ∅)
    (hc : ∀ b u, ((H b u).card:ℝ) ≤ L)
    (hs : ∀ v, ∑ b, (arcLaw X a b).prob (fun u => v ∈ H b u) ≤ ρ) (b : Arc V) :
    through (footprint (fun i => {i})) (fun t => (independent (sample P a)).mean
      (productTest (fun i => {i}) (flags H) 1 4 (1/10) t)) b ≤ 2*(activity p J b*L)*ρ/(1/10) := by
  refine pair_risk _ (sample P a) (fun i => {.inl i}) _ (flags_dep H) ?_
    (by norm_num) hρ (flags_nn H) ?_ (flags_total P a H hL hz hc b)
  · intro i l h
    simpa using h
  intro v
  simp only [flags_mean]
  exact hs v

end LinearCycles.Sampling
end
