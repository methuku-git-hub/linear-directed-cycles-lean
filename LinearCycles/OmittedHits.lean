module

public import LinearCycles.NormalizerCost

/-! The expected number of omitted contacts is at most the single site bound times the number of sites in the omitted ball. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {q : Item Ω} {x : Proposals Ω} {v : V}
    {P : ∀ i, Law (Option (Ω i))} {θ : ℝ} {R U : Retained V} {B : Finset V}

def seen (D : Lists I V Ω) (v : V) (i : I) (a : Option (Ω i)) : ℝ :=
  if v ∈ D.offered i a then 1 else 0

def visitsAt (D : Lists I V Ω) (v : V) (x : Proposals Ω) := ∑ i, D.seen v i (x i)

def contacts (D : Lists I V Ω) (B : Finset V) (x : Proposals Ω) := ∑ v ∈ B, D.visitsAt v x

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem seen_nn (D : Lists I V Ω) (v : V) (i : I) (a : Option (Ω i)) : 0 ≤ D.seen v i a := by
  rw [seen]
  split <;> norm_num

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem visitsAt_nn (D : Lists I V Ω) (v : V) (x : Proposals Ω) : 0 ≤ D.visitsAt v x :=
  sum_nonneg fun _ _ => seen_nn _ _ _ _

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem contacts_nn (D : Lists I V Ω) (B : Finset V) (x : Proposals Ω) :
    0 ≤ D.contacts B x := sum_nonneg fun _ _ => visitsAt_nn _ _ _

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem struck_visit (hs : D.struck q x v) : 1 ≤ D.visitsAt v x := by
  obtain ⟨_,i,hi,_⟩ := hs
  have hh := single_le_sum (f := fun i => D.seen v i (x i))
    (fun _ _ => seen_nn _ _ _ _) (mem_univ i)
  rwa [seen,ite_eq_left hi] at hh

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem struck_contact (hs : D.struck q x v) (hv : v ∈ B) : 1 ≤ D.contacts B x :=
  (struck_visit hs).trans (single_le_sum (f := fun v => D.visitsAt v x)
    (fun _ _ => visitsAt_nn _ _ _) hv)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem removed_contact (hr : R.hit D q x) (hu : ¬ U.hit D q x) :
    1 ≤ D.contacts (R.sites \ U.sites) x := by
  obtain ⟨v,hv,he⟩ := hr
  exact struck_contact he (mem_sdiff.mpr ⟨hv,fun h => hu ⟨v,h,he⟩⟩)

theorem mean_visit (D : Lists I V Ω) (P : ∀ i, Law (Option (Ω i))) (v : V) :
    (independent P).mean (D.visitsAt v) = Rejection.labelLoad P D.offered v :=
  by
    refine (sum_mean P (D.seen v)).trans (sum_congr rfl fun i _ => ?_)
    unfold Law.prob
    refine (P i).congr fun a _ => ?_
    by_cases hv : v ∈ D.offered i a <;> simp [seen,hv]

theorem mean_contacts (hl : ∀ v, Rejection.labelLoad P D.offered v ≤ θ) (B : Finset V) :
    (independent P).mean (D.contacts B) ≤ B.card * θ := by
  unfold contacts
  rw [Law.sum]
  refine (sum_le_sum (s := B) (fun v _ => (D.mean_visit P v).le.trans (hl v))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

end Lists

end LinearCycles.ListChoice
end
