module

public import LinearCycles.CommonLength
public import LinearCycles.DiffuseCycle

/-! From a common mixture and the two types of list tests to all hypotheses
on the transition kernel required by the center construction. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {I : Type} [Fintype I] {w : I → ℝ} {len : I → ℕ} {F : I → Kernel V}
variable {D ξ : ℝ} {E : Kernel V} {j : I}

def productLaw (len : I → ℕ) (w : I → ℝ) (F : I → Kernel V) (j : I) (E : Kernel V) :=
  conv (conv (kept (Retain w len) w F) (F j)) E

theorem Chosen.diffuse (h : Chosen X len w F j) (e : V)
    (he : Stochastic X E) {s r : ℕ} {P : ℝ} (hr : 1 ≤ r) (hs : s+s+s ≤ r)
    (hp : 100 ≤ P) (hd : 0 < D) (hv : growth (undirected X) e (100*r) ≤ P)
    (hF : ∀ i, Retain w len i → Span X s (F i)) (hE : Span X s E)
    (hm : ∀ a b, F j a b ≤ D⁻¹)
    (hg : ∀ i, Retain w len i → Guess E (F i) D ξ ∨ Guess E (conv (F i) (F j)) D ξ) :
    Diffuse X e r (productLaw len w F j E) D P ξ := by
  let p := Retain w len
  let A (i : Subtype p) := F i.val
  have hA (i) : Stochastic X (A i) := h.law _
  have hw (i) : 0 ≤ normalize p w i := div_nonneg (h.nonneg _) h.mass_pos.le
  have ht := normalize_sum h.mass_pos
  have hh := blend_stochastic hw ht hA
  have ha := h.law j
  have hu := conv_stochastic (conv_stochastic hh ha) he
  refine ⟨hr,hp,hd,hu,?_,hv,?_,max_step he (conv_max hh hm),?_⟩
  · have hb := blend_span (normalize p w) (F := A) (fun i => hF i.val i.property)
    intro a b hab
    exact ((((hb.comp (hF j h.selected)).comp hE) a b hab)).mono hs
  · intro a b hab
    exact (contract hu a b).trans ((variation_comp he _ _ _).trans
      ((variation_comp ha _ _ _).trans (h.smooth a b hab)))
  refine Guess.bad_middle (terminal_guess hw ht hA ha he ?_) hu hd
  intro i
  exact (hg i.val i.property).elim (fun h' => h'.append ha) id

end LinearCycles.Kernel
end
