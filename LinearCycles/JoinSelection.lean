module

public import LinearCycles.JoinObservation
public import LinearCycles.AdditionalCosts

/-! After all local tests, control the total charge over all successful adjacent turns by twice the expectation estimate for the original sample. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {f g : A → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V} {e h k : Arc V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (hF : Frame X r K D τ m T E Z)
  (he : ∀ u j v, P.rejected u j v → T u j v = 0)
  (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
variable (F : A → A → ℝ) (hn : ∀ a b, 0 ≤ F a b)

omit [Fintype V] in
theorem charge_coordinates (e k : Arc V) :
    ∃ S : Finset (Coordinate V), S.card ≤ 5 ∧ Depends S (chargeJoin F Z W T e k (X := X)) := by
  let h := middleArc e k
  let l : List (Coordinate V) := [.inl e,.inl h,.inl k,.inr (e,h),.inr (h,k)]
  refine ⟨l.toFinset,l.toFinset_card_le.trans (by simp [l]),?_⟩
  intro x y hh
  have hl : Agree (coordinates (e,h)) x y := fun i hi => hh i (by
    simp [coordinates] at hi
    simp [l]; tauto)
  have hr : Agree (coordinates (h,k)) x y := fun i hi => hh i (by
    simp [coordinates] at hi
    simp [l]; tauto)
  have ha := record_local Z W T _ hl
  have hb := record_local Z W T _ hr
  unfold h at ha hb
  simp only [chargeJoin,joinedLoad,load,ha,hb]

def chains (Z : Finset V) := (Z ×ˢ Z) ×ˢ (Z ×ˢ Z)

def totalJoin (Z : Finset V) (W : Kernel V) (T : Triple V) (x : Draw X A) :=
  ∑ q ∈ chains Z, chargeJoin F Z W T q.1 q.2 x

include hF he hn in
theorem join_selection (a' : Rates p (joint T Z o)) :
    CanImpose (sample P a') (fun x => totalJoin F Z (arcWeight T Z o) T x ≤
      2 * (4096*p^3*m^2 * (P.join P).bill (observe F))) := by
  refine extra_sum _ (chains Z) (fun q => chargeJoin F Z (arcWeight T Z o) T q.1 q.2)
    (fun _ _ => charge_join_nonneg F hn _ _) (fun _ _ => charge_coordinates F _ _) ?_
  rw [chains,sum_product]
  exact charge_join_bound P hF he F hn a'

end LinearCycles.Sampling
end
