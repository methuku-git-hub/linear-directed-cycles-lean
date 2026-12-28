module

public import LinearCycles.CutDecoder

/-! Verifying all input conditions for the cut encoder from the kernel. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open Finset DirectedCycles Prune
open scoped Classical

variable {V : Type} [Fintype V] {X R : Digraph V} {K : Kernel V} {T : Triple V}
  {D τ B : ℝ} {Z S : Finset V}

theorem cut_local (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) (hd : 0 < D) (hS : S ⊆ Z)
    (e : V) (d : V → Prop) (v a : V) (hr : 99/100 ≤ reverseMass K D R v) :
    let U := decoder K D B R Z T e
    (cutSlot ht c h hb hp (by linarith) e S d a).Local
      (U.h v a) (score K Z B v S) (U.r v a) := by
  intro U
  by_cases ha : a ∈ reps K D R v
  · have hh := weighted_score c hk hb hp hs hS hd v a hr ha e (d a)
    refine ⟨?_,?_,hh.1,hh.2⟩
    · simpa [U,decoder,ha] using (repWeight_pos hk hd hr ha).le
    intro j
    change 0 ≤ U.r v a j ∧ U.r v a j ≤ follows T Z e a j
    simp only [U,decoder,ha,true_and]
    split
    next hj => exact ⟨mul_nonneg (repWeight_pos hk hd hr ha).le (score_nonneg hk hb _ _ _),
      eligible_bound c h hk hb hp hs hd e hr hj⟩
    exact ⟨le_refl _,following_nonneg h (by linarith) _ _ _⟩
  refine ⟨by simp [U,decoder,ha],?_,by simp [U,decoder,ha],by simp [U,decoder,ha]⟩
  intro j
  simp only [U,decoder,ha,false_and,ite_false,le_refl,true_and]
  exact following_nonneg h (by linarith) _ _ _

theorem reps_near {r : ℕ} (hg : Span X r K) (v : V) :
    reps K D R v ⊆ around X r v := by
  intro a ha
  exact mem_around.mpr (reverse_underlying (hg.under _ _ (mem_filter.mp ha).2.1))

theorem cut_input (ht : VertexTransitive X) (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hp : 0 < τ)
    (hs : τ ≤ 1/10^6) (hd : 0 < D) (hS : S ⊆ Z)
    {r : ℕ} (hg : Span X r K) (e : V) (d : V → Prop)
    (hr : ∀ v, 99/100 ≤ reverseMass K D R v)
    (P : Finset V) (E : V → Prop)
    (hm : ∀ v ∈ P, Mixed K Z B S v) (he : ∀ v ∈ P, ∀ a ∈ around X r v, E a) :
    Record.Input (decoder K D B R Z T e) (cutSlot ht c h hb hp (by linarith) e S d)
      (fun v => score K Z B v S) (D/20) (around X r) P E := by
  refine ⟨fun _ => rfl,fun v a => cut_local ht c h hk hb hp hs hd hS e d v a (hr v),
    ?_,?_,fun v => score_range c hk hb (by nlinarith) v hS,hm,he⟩
  · intro v a ha
    have hn : a ∉ reps K D R v := fun h' => ha (reps_near hg v h')
    simp [decoder,hn]
  intro v
  simp only [decoder,← sum_filter]
  simpa only [filter_mem_eq_inter,univ_inter] using repWeight_sum (hr v)

theorem center_near (c : Centers K D τ B T R X Z)
    (h : Pruned X (Q K) τ T R) (hk : Stochastic X K) (hb : 0 < B) (hτ : τ^2 ≤ 1/2)
    {r : ℕ} (hg : Span X r K) (e a j : V) (he : 0 < follows T Z e a j) :
    j ∈ around X (3*r) a := by
  have h₀ : 0 ≤ left (share T Z) a j := sum_nonneg fun _ _ => share_nonneg h _ _ _
  have h₁ : 0 < left (share T Z) a j :=
    lt_of_le_of_ne h₀ fun h' => (ne_of_gt he) (by simp [follows,← h'])
  have hq : Q K a j ≠ 0 := fun hz => by
    have hu := (share_upper c h hk hb hτ a j).1
    rw [hz,mul_zero] at hu
    exact (not_lt_of_ge hu) h₁
  exact mem_around.mpr (hg.Q.under _ _ hq)

end LinearCycles.Kernel
end
