module

public import LinearCycles.ItineraryMix
public import LinearCycles.Junction

/-! Apply the retained length law, append the longest retained length and then the independent tail. A full two-sided turn has at most eighteen constituents. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Itinerary
variable {F : I → Kernel V} {j : I} {len : I → ℕ} {w : I → ℝ}
    (h : Chosen X len w F j) (D : ∀ i : Subtype (Retain w len), Itinerary X (F i.val) B)
    (t : Itinerary X L B) {f : B → ℝ}

include h in
theorem rate (i : Subtype (Retain w len)) : 0 ≤ normalize (Retain w len) w i :=
  div_nonneg (h.nonneg _) h.mass_pos.le

def first (h : Chosen X len w F j) (D : ∀ i : Subtype (Retain w len), Itinerary X (F i.val) B) :
    Itinerary X (kept (Retain w len) w F) B :=
  choose D (rate h) (normalize_sum h.mass_pos)

def product (h : Chosen X len w F j) (D : ∀ i : Subtype (Retain w len), Itinerary X (F i.val) B)
    (t : Itinerary X L B) : Itinerary X (productLaw len w F j L) B :=
  ((first h D).append (D ⟨j,h.selected⟩)).append t

variable (hD : ∀ i, (D i).width 1) (ht : t.width 1)

include hD ht in
theorem product_width : (product h D t).width 3 := by
  have h₁ : (first h D).width 1 := choose_width D (rate h) (normalize_sum h.mass_pos) hD
  exact append_width _ _ (append_width _ _ h₁ (hD ⟨j,h.selected⟩)) ht

include hD ht in
theorem turn_width : (product h D t).passage.width 18 :=
  passage_width _ (product_width h D t hD ht)

theorem product_loss (hD : ∀ i, (D i).loss ≤ b) (ht : t.loss = 0) :
    (product h D t).loss ≤ 2*b := by
  have hl : (first h D).loss ≤ b := choose_loss D (rate h) (normalize_sum h.mass_pos) hD
  let m : Subtype (Retain w len) := ⟨j,h.selected⟩
  refine (append_loss ((first h D).append (D m)) t).trans ?_
  linarith only [append_loss (first h D) (D m),ht,hD m,hl]

theorem product_bill (hf : ∀ z, 0 ≤ f z) (hD : ∀ i, (D i).bill f ≤ b) (ht : t.bill f = 0) :
    (product h D t).bill f ≤ 2*b := by
  have hl : (first h D).bill f ≤ b := choose_bill D (rate h) (normalize_sum h.mass_pos) hD
  let m : Subtype (Retain w len) := ⟨j,h.selected⟩
  refine (append_bill ((first h D).append (D m)) t hf).trans ?_
  linarith only [append_bill (first h D) (D m) hf,ht,hD m,hl]

theorem turn_loss (hD : ∀ i, (D i).loss ≤ b) (ht : t.loss = 0) :
    (product h D t).passage.loss ≤ 8*b :=
  (product h D t).passage_loss.trans (by linarith only [product_loss h D t hD ht])

theorem turn_bill (hf : ∀ z, 0 ≤ f z) (hD : ∀ i, (D i).bill f ≤ b) (ht : t.bill f = 0) :
    (product h D t).passage.bill f ≤ 8*b :=
  ((product h D t).passage_bill hf).trans (by linarith only [product_bill h D t hf hD ht])

end Itinerary

end LinearCycles.Sampling
end
