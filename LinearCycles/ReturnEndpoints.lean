module

public import LinearCycles.ReturnProbe

/-! The endpoints of every supported path contribute with probability one. This gives a common bound for all three ways a long constituent can witness separation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

variable (P : Paths X K A)

theorem below_entry {f g : A → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hh : ∀ a, P.value u v a ≠ 0 → f a ≤ g a) :
    P.measure f u v ≤ P.bill g := by
  refine (restrict_measure P hh).trans ?_
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, P.measure g i j)
      (fun _ _ => sum_nonneg fun _ _ => P.measure_nn hg _ _) (mem_univ u))
  exact single_le_sum (f := P.measure g u) (fun _ _ => P.measure_nn hg _ _) (mem_univ v)

theorem probe_bound (far : V → V → Prop) (start stop : A → V)
    (hit : V → A → ℝ) (both : V → V → A → ℝ)
    (hh : ∀ v a, 0 ≤ hit v a) (hb : ∀ v w a, 0 ≤ both v w a)
    (he : ∀ u w a, P.value u w a ≠ 0 → start a = u ∧ stop a = w ∧
      both u w a = 1 ∧ (∀ v, both u v a = hit v a) ∧ (∀ v, both v w a = hit v a))
    (hs : ∀ v, P.bill (hit v) ≤ M)
    (hd : ∀ u w, far u w → P.bill (both u w) ≤ M * δ) (hδ : 0 ≤ M * δ) (v : V) :
    Bounds P (fun a => probe far (start a) (stop a) v (hit v a) (hh v a)) M δ := by
  let g := fun u w a => if far u w then both u w a else 0
  have hg (u w a) : 0 ≤ g u w a := by
    dsimp [g]
    split
    · exact hb _ _ _
    · exact le_rfl
  have hc (u w) : P.bill (g u w) ≤ M * δ := by
    by_cases h : far u w
    · simpa only [g,h,↓reduceIte] using hd u w h
    · simp only [g,h,↓reduceIte,P.bill_zero,hδ]
  refine ⟨hs v,?_,?_,?_,zero_cost P _ (fun _ => rfl) hδ⟩
  · intro x y
    refine le_trans (below_entry P (hg x y) ?_) (hc x y)
    intro a ha
    obtain ⟨h₁,h₂,h₃,_⟩ := he x y a ha
    simp only [probe,h₁,h₂,g,h₃,le_refl]
  · intro x
    refine le_trans (below_row P (hg x v) ?_) (hc x v)
    intro y a ha
    obtain ⟨h₁,_,_,h₂,_⟩ := he x y a ha
    simp only [probe,h₁,g,h₂,le_refl]
  · intro y
    refine le_trans (below_col P (hg v y) ?_) (hc v y)
    intro x a ha
    obtain ⟨_,h₁,_,_,h₂⟩ := he x y a ha
    simp only [probe,h₁,g,h₂,le_refl]

theorem single_bound (b : A → Y) (f : Y → Counts) (h : Bounds P (fun a => f (b a)) M δ) :
    Limited (Itinerary.single P b) f M δ := by
  have he : test (Itinerary.single P b) f = fun a : A => f (b a) :=
    funext fun _ => count_one _ _
  rw [Limited,he]
  exact h

end Returns
end LinearCycles.Sampling
end
