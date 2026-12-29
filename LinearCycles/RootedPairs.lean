module

public import LinearCycles.RootListCount

/-! Combine the choice of the list with the bound for rooted exploration, retaining the list index even when several lists give the same witness. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {L V : Type} {J : L → Finset E} {t : L → ℝ} {src dst : E → V}
  {D R ℓ : ℝ}
variable [Fintype L] (g : CountData N J t d R ℓ)

include g in
theorem CountData.pairs (hn : Symmetric N) (hU : (U.card:ℝ) ≤ exp (2*ℓ)*d)
    (S : Finset (L × Finset E))
    (hs : ∀ i ∈ S, Rooted N (J i.1) i.2 ∧ i.2.card = k ∧ t i.1 ≤ k ∧
      ∃ x ∈ i.2, x ∈ U) :
    (S.card:ℝ) ≤ exp ((9+3*R)*k) := by
  by_cases he : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp he,(exp_pos _).le]
  obtain ⟨j,hj⟩ := he
  have hk := (g.floor j.1).trans (hs j hj).2.2.1
  have hh : ((S.image Prod.fst).card:ℝ) ≤ exp ((9+2*R)*k) := by
    refine g.lists hk hU _ ?_
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨hr,ha,ht,x,hx,hu⟩ := hs i hi
    exact ⟨hr.near hn ha.le hx hu,ht⟩
  rw [show (9+3*R)*(k:ℝ) = (9+2*R)*k + R*k by ring]
  refine exp_price (fun i l => i.1 = l) (fun i hi => ⟨i.1,mem_image_of_mem _ hi,rfl⟩) hh ?_
  intro l hl
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  let Y := S.filter fun u => u.1 = i.1
  have hf : Set.InjOn Prod.snd (↑Y : Set (L × Finset E)) := by
    intro u hu v hv h
    exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) h
  have hc := (g.size i.1).trans (mul_le_mul_of_nonneg_left (hs i hi).2.2.1 (by norm_num))
  rw [← card_image_of_injOn hf]
  refine rooted_exp g.degree g.span hc _ ?_
  intro W hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rw [← hy']
  exact ⟨(hs y hy).2.1,(hs y hy).1⟩

end LinearCycles.Cascade
end
