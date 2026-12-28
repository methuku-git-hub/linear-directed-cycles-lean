module

public import LinearCycles.ExitOrder

/-! Joining the circuits in two passes, while controlling the final
assignment relative to the initial permutation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]
variable {V : Type} (src dst : E → V)

theorem fiber_constant (f : E → ℤ)
    (he : ∀ b < 2, ∀ p ∈ pairs src b, f p.1 = f p.2)
    (i j : E) (h : src i = src j) : f i = f j := by
  obtain ⟨k,hs,hk⟩ := rank_below src i 0 (Nat.zero_le _)
  have aux (n : ℕ) (a : E) (ha : src a = src k) (hn : rank src a = n) : f a = f k := by
    induction n generalizing a with
    | zero => rw [rank_injective src ha (hn.trans hk.symm)]
    | succ n ih =>
      obtain ⟨c,hc,hc'⟩ := rank_below src a n (by omega)
      have hm : (c,a) ∈ pairs src (n%2) :=
        mem_filter.mpr ⟨mem_univ _,hc,by simpa [hc'],by simp [hc']⟩
      exact (he _ (Nat.mod_lt n (by decide)) (c,a) hm).symm.trans
        (ih c (hc.trans ha) hc')
  exact (aux _ i hs.symm rfl).trans (aux _ j (h.symm.trans hs.symm) rfl).symm

def Crosses : Prop :=
  ∀ U : Finset V, (∃ i, src i ∈ U) → (∃ j, src j ∉ U) → ∃ k, src k ∈ U ∧ dst k ∉ U

theorem join (π : Perm E) (hπ : ∀ i, src (π i) = dst i) (hc : Crosses src dst) :
    ∃ τ : Perm E, (∀ i, Near src 2 (π i) (τ i)) ∧ ∀ i j, τ.SameCycle i j := by
  obtain ⟨σ,ha,ha'⟩ := pass _ (pairs_separate src 0) π
  obtain ⟨τ,hb,hb'⟩ := pass _ (pairs_separate src 1) σ
  refine ⟨τ,fun i => near_trans src (moves_near src (ha i)) (moves_near src (hb i)),?_⟩
  intro i j
  let f := fun k => if τ.SameCycle i k then (1:ℤ) else 0
  have hτ : Stable τ f := by intro k; simp only [f,Perm.sameCycle_apply_right]
  obtain ⟨hσ,h₁⟩ := hb' f hτ
  obtain ⟨hp,h₀⟩ := ha' f hσ
  have he : ∀ b < 2, ∀ p ∈ pairs src b, f p.1 = f p.2 := by
    intro b hb
    interval_cases b
    · exact h₀
    · exact h₁
  let U := (univ.filter fun k => f k = 1).image src
  have hu (k : E) : src k ∈ U ↔ f k = 1 := by
    constructor
    · intro h
      obtain ⟨a,ha,e⟩ := mem_image.mp h
      exact (fiber_constant src f he k a e.symm).trans (mem_filter.mp ha).2
    · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := hc U ⟨i,(hu i).mpr (ite_eq_left (Perm.SameCycle.refl _ _))⟩
    ⟨j,by rw [hu]; simp [f,hn]⟩
  exact hk' (by rw [← hπ,hu,hp]; exact (hu k).mp hk)

end LinearCycles.Tour
end
