module

public import LinearCycles.LocalCorrection

/-! An offer can affect a correction only if it meets a ball about a strong site. An additional weak hit can change the hit indicator. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {x' : Proposals Ω}
variable {o : Option (Ω i)}


def closeOffer (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (i : I) (o : Option (Ω i)) :=
  ∃ v ∈ D.foot q, D.strong q.1 v ∧ ∃ z ∈ D.offered i o, S.metric.dist v z ≤ 4*(S.height:ℝ)

def weakOffer (D : Lists I V Ω) (q : Item Ω) (i : I) (o : Option (Ω i)) :=
  ∃ v ∈ D.foot q, v ∈ D.offered i o ∧ D.weakHit q.1 i v

def relevant (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (i : I) (o : Option (Ω i)) :=
  S.closeOffer D q i o ∨ weakOffer D q i o

section
omit [Fintype I] [∀ i, Fintype (Ω i)]

omit [DecidableEq I] in
theorem inactive_irrelevant (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (i : I) :
    ¬ S.relevant D q i none := by
  simp [relevant,closeOffer,weakOffer,no_offer]

theorem unseen (hj : β ∈ (S.full D q).keys) (hu : ¬ S.closeOffer D q i o) (x : Proposals Ω) :
    S.sameVisits D β (Function.update x i o) (Function.update x i none) := by
  intro v hv j
  by_cases he : j = i
  · subst j
    rw [Function.update_self,Function.update_self,no_offer,iff_false_intro (notMem_empty _),
      iff_false]
    intro hh
    obtain ⟨⟨_,hs,hz,_⟩,ht⟩ := key_full.mp hj
    have hk : (β.2:ℝ) ≤ S.height := by exact_mod_cast S.below _ (mem_filter.mp ht).1
    exact hu ⟨_,hz,hs,v,hh,hv.trans (by linarith only [hk])⟩
  rw [Function.update_of_ne he,Function.update_of_ne he]

omit [DecidableEq I] in
theorem immediate_close (hv : v ∈ D.foot q) (hs : D.strong q.1 v) (ho : v ∈ D.offered i o)
    (S : Scheme V) : S.closeOffer D q i o :=
  ⟨v,hv,hs,v,ho,by rw [S.metric.self]; positivity⟩

theorem struck_same (h : ∀ v ∈ D.foot q, v ∈ D.offered i o →
    (v ∉ D.ends q.1 ∨ v ∉ D.ends i) → v ≠ z)
    (x : Proposals Ω) :
    D.struck q (Function.update x i o) z ↔ D.struck q (Function.update x i none) z := by
  unfold struck
  refine and_congr_right fun hz => exists_congr fun j => ?_
  by_cases he : j = i
  · subst j
    rw [Function.update_self,Function.update_self,no_offer]
    exact ⟨fun ⟨hv,ha⟩ => False.elim (h z hz hv ha rfl),fun h' =>
      False.elim (notMem_empty _ h'.1)⟩
  rw [Function.update_of_ne he,Function.update_of_ne he]

theorem hard_same (hu : ¬ S.closeOffer D q i o) (R : Retained V) (x : Proposals Ω) :
    R.hard D q (Function.update x i o) ↔ R.hard D q (Function.update x i none) := by
  refine exists_congr fun z => and_congr_right fun _ => and_congr_left fun hs => ?_
  refine struck_same (fun v hv he _ hh => ?_) x
  subst v
  exact hu (immediate_close hv hs he S)

theorem irrelevant_hit (hu : ¬ S.relevant D q i o) (R : Retained V) (x : Proposals Ω) :
    R.hit D q (Function.update x i o) ↔ R.hit D q (Function.update x i none) := by
  refine exists_congr fun z => and_congr_right fun _ => ?_
  refine struck_same (fun v hv he hl _ => ?_) x
  by_cases hs : D.strong q.1 v
  · exact hu (.inl (immediate_close hv hs he S))
  exact hu (.inr ⟨v,hv,he,hl.resolve_left (mt (D.covers q.1 v) hs),hs⟩)

end
end Scheme

end LinearCycles.ListChoice
end
