module

public import LinearCycles.CascadeStep

/-! If all large rooted witnesses have been excluded, simultaneous bounds on each small remaining clique and its lost partners follow. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {O : Finset (E × E)} {p : Finset E → E → Prop} {S H : Finset E}
  {K cap : ℝ}
variable {L : Type} {J : L → Finset E} {b : L → ℝ}

def Clean (N : E → Finset E) (O : Finset (E × E)) (p : Finset E → E → Prop) (K cap : ℝ)
    (S : Finset E) : Prop :=
  (∀ x ∉ S, ¬p S x) ∧ ∀ H, H.Nonempty → Disjoint S H → (H.card:ℝ) ≤ cap →
    Clique N H → 20 * (fresh O S H).card < K * (H.card:ℝ)

theorem Local.clean [Fintype E] (l : Local N O p) (hn : ∀ x, x ∈ N x) (hk : 0 ≤ K)
    (hc : 1 ≤ cap) (hb : ∀ l, 0 < b l) (ho : ¬Obstruction N J b (paid O p K) cap) :
    ∃ S, Under J b S ∧ Clean N O p K cap S := by
  have hf : paid O p K ∅ := by simp [paid,debt,innerOffers]
  obtain ⟨S,hs,_,he⟩ := stop hb hf ho (Step N O p K cap) (fun _ _ h =>
    ⟨h.1,h.2.1,h.2.2.1,fun hv => l.advance hk hv h⟩)
  refine ⟨S,hs,?_,?_⟩
  · intro x hx hp
    exact he {x} ⟨singleton_nonempty _,by simpa using hx,by simpa using hc,
      by simpa [Clique] using hn x,Or.inl (by simpa using hp)⟩
  intro H hh hd hu ha
  exact lt_of_not_ge (fun h => he H ⟨hh,hd,hu,ha,.inr h⟩)

theorem Clean.single (h : Clean N O p K cap S) (hn : x ∈ N x) (hc : 1 ≤ cap)
    (hx : x ∉ S) : 20 * ((fresh O S {x}).card:ℝ) < K := by
  simpa using h.2 {x} (singleton_nonempty _) (by simpa using hx)
    (by simpa using hc) (by simpa [Clique] using hn)

end LinearCycles.Cascade
end
