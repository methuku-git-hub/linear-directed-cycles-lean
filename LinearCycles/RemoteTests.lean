module

public import LinearCycles.AvoidCosts

/-! Delete tests centered near an observation. The other tests are independent of it, including for tests defined only on the positive support. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}
namespace Family
variable (F : Family V Ω)


def remote (X : Digraph V) (r : ℕ) (W : Finset V) (J : Finset F.Id) :=
  J \ W.biUnion (F.close X r)

variable (h : F.Bounds P X r o L H) (hl : 0 ≤ L) (hh : L+5 ≤ H)
include h

theorem remote_bill (W : Finset V) (J : Finset F.Id) :
    ∑ i ∈ J \ F.remote X r W J, bill F.size L i ≤ (W.card:ℝ)/4 := by
  have he : J \ F.remote X r W J ⊆ W.biUnion (F.close X r) :=
    fun i hi => by
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact Classical.byContradiction fun hu => hn (mem_sdiff.mpr ⟨hi,hu⟩)
  refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => (exp_pos _).le)).trans ?_
  refine (Tour.sum_charge W (F.close X r) _ (fun _ => (exp_pos _).le)).trans ?_
  refine (sum_le_sum fun v _ => total_bill F.size L (F.close X r v)
    (fun i _ => h.positive i) (h.number v)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one_div]

theorem remote_mean {W : Finset V} {f : (∀ i, Ω i) → ℝ}
    (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x y, (independent P).mass x ≠ 0 → (independent P).mass y ≠ 0 →
      Agree (region X r o W) x y → f x = f y) (J : Finset F.Id) :
    (independent P).mean (fun x => if F.safe J x then f x else 0) ≤
      (independent P).mean f * F.success P (F.remote X r W J) := by
  let T := F.remote X r W J
  let U (i : F.Id) := region X r o (F.centers i)
  let a := fun x => f (project P x)
  let b := fun x => flag (F.safe T) (project P x)
  have ha : Depends (region X r o W) a :=
    fun x y hy => hs _ _ (project_mass P x) (project_mass P y) (project_agree P hy)
  have hb : Depends (T.biUnion U) b := by
    intro x y hy
    have he (i : F.Id) (hi : i ∈ T) : F.bad i (project P x) ↔ F.bad i (project P y) :=
      h.reads i _ _ (project_mass P x) (project_mass P y)
        (project_agree P (fun k hk => hy k (mem_biUnion.mpr ⟨i,hi,hk⟩)))
    have ht : F.safe T (project P x) ↔ F.safe T (project P y) :=
      ⟨fun hh i hi => mt (he i hi).mpr (hh i hi),fun hh i hi => mt (he i hi).mp (hh i hi)⟩
    simp only [b,flag,ht]
  have hd : Disjoint (region X r o W) (T.biUnion U) := by
    refine disjoint_left.mpr fun k hk ht => ?_
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp ht
    obtain ⟨v,hv,he⟩ := (mem_filter.mp hk).2
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr
      ⟨mem_univ _,((mem_filter.mp hu).2).chain (reverse_underlying he) (by omega)⟩⟩)
  have he : (independent P).mean a = (independent P).mean f :=
    Law.congr _ fun x hx => by simp [a,project_fixed P hx]
  have hh := independent_mul P _ ha hb hd
  rw [he,show (independent P).mean b = F.success P T from project_prob P (F.safe T)] at hh
  refine le_trans (b := (independent P).mean (fun x => if F.safe T x then f x else 0))
    (Law.mono _ ?_) (le_of_eq ((Law.congr _ ?_).trans hh))
  · intro x
    by_cases hx : F.safe J x
    · have ht : F.safe T x := fun i hi => hx i (sdiff_subset hi)
      simp [hx,ht]
    simp only [ite_eq_right hx]
    split
    · exact hf x
    exact le_rfl
  intro x hx
  simp [a,b,project_fixed P hx,flag,mul_ite]

end Family

end LinearCycles.Law
end
