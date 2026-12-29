module

public import LinearCycles.PriceSupport

/-! A single family, its restrictions and the sum of losses at its bulk ends can all be read from coordinates capable of reserving sites in that family. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {S : Finset ι} {A : Finset (Place p × V)} {v : V}
namespace Stage
variable (s : Stage E p J n F₀ D₂) (h : Ready F₀ W)
    (hc : Carried W) (hy : Housed F Y) (he : E.withinSites S Y)
include hc hy he

theorem family_local :
    (familyTests E s.scale s.site h.charge F₀ h.active W).Local S Y := by
  refine ⟨?_,fun _ _ _ _ _ _ _ => rfl,he⟩
  rintro o ⟨⟨A,ha⟩,_⟩ i hi
  exact hy.seen (hc o A ha) (F.inside (h.active o hi))

theorem loss_local : (s.losses h (F.endBulk N D₂)).Local S Y := by
  refine ⟨?_,?_,he⟩
  · rintro ⟨o,j⟩ ⟨⟨A,ha⟩,_⟩ i hi
    exact hy.seen (hc o A ha) (F.inside (h.active o hi))
  rintro ⟨o,j⟩ ⟨⟨A,ha⟩,x,hx,hv⟩ u w _ _ hw
  have hj : j ∈ S := by
    have hh : E.hit (F.endBulk N D₂ o) j (x j) := by
      by_contra hn
      exact hv (ite_eq_right hn)
    obtain ⟨v,hm,hr⟩ := hh
    obtain ⟨i,hi,_,rfl⟩ := (Sites.Family.mem_endBulk.mp hm).1
    exact he x hx j _ (hy.seen (hc o A ha) hi) hr
  simp only [losses,Collection.endTerms,hw _ hj]

omit he in
theorem restricted_empty (f : V → T → Prop) (hs : ∀ v o, f v o → visits F v o) (hv : v ∉ Y)
    (A : Finset (Place p × V)) (x : ∀ i, Ω i) : ¬s.bad (h.restrict (f v)) A x := by
  have hz (o : T) : (restrict W (f v) o).value A = 0 := by
    by_cases hh : f v o
    · have hp : (W o).value A = 0 := by
        by_contra hn
        have hp := lt_of_le_of_ne ((W o).nonneg A) (Ne.symm hn)
        exact hv (hy v (site_nonzero (hc o A hp) (hs _ _ hh)))
      simp [restrict,Prices.onlyIf,hp]
    simp [restrict,Prices.onlyIf,hh]
  let L := familyTests E s.scale s.site h.charge F₀ (h.restrict (f v)).active (restrict W (f v))
  have hzero (j : ℕ) : (L.tests A).total J j x = 0 := by
    rw [L.total_plain (fun _ _ => rfl)]
    simp [Collection.sumAt,L,familyTests,Prices.adjusted,weight,hz]
  rintro ⟨j,_,_,hj⟩
  change cutoff N (3*D₂) ≤ |(L.tests A).total J (j+1) x - (L.tests A).total J 0 x| at hj
  rw [hzero,hzero,sub_zero,abs_zero] at hj
  have hp := s.scale.pos
  exact (show 0 < cutoff N (3*D₂) by unfold cutoff; positivity).not_ge hj

end Stage

end LinearCycles.Guards
end
