module

public import LinearCycles.ItineraryProduct

/-! A bound on the distance from the start to each marked site and to the endpoint. It respects concatenation and mixtures of records. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Itinerary
variable (s : Itinerary X K B) (t : Itinerary X L B)
    {mark : B → V → Prop} {n l : ℕ}

def carries (mark : B → V → Prop) (n : ℕ) :=
  ∀ a b z, s.paths.value a b z ≠ 0 → ReachWithin (undirected X) n a b ∧
    ∀ y ∈ s.parts z, ∀ v, mark y v → ReachWithin (undirected X) n a v

theorem carries_single (P : Paths X K A) (f : A → B)
    (h : ∀ a b z, P.value a b z ≠ 0 → ReachWithin (undirected X) n a b ∧
      ∀ v, mark (f z) v → ReachWithin (undirected X) n a v) :
    (single P f).carries mark n := by
  intro a b z hz
  obtain ⟨hb,hv⟩ := h a b z hz
  refine ⟨hb,fun y hy => ?_⟩
  have he : y = f z := List.mem_singleton.mp hy
  exact he.symm ▸ hv

theorem carries_mono (hs : s.carries mark n) (h : n ≤ l) : s.carries mark l := by
  intro a b z hz
  obtain ⟨hb,hv⟩ := hs a b z hz
  exact ⟨hb.mono h,fun y hy v hm => (hv y hy v hm).mono h⟩

theorem carries_append (hs : s.carries mark n) (ht : t.carries mark l) :
    (s.append t).carries mark (n+l) := by
  intro a b z hz
  have h₀ : s.paths.value a z.1 z.2.1 * t.paths.value z.1 b z.2.2 ≠ 0 := hz
  obtain ⟨hu,hu'⟩ := hs a _ _ (left_ne_zero_of_mul h₀)
  obtain ⟨hv,hv'⟩ := ht _ b _ (right_ne_zero_of_mul h₀)
  refine ⟨hu.trans hv,fun y hy w hw => ?_⟩
  rcases List.mem_append.mp hy with he|he
  · exact (hu' y he w hw).mono (by omega)
  exact hu.trans (hv' y he w hw)

theorem carries_either (hs : s.carries mark n) (ht : t.carries mark n) :
    (s.either t).carries mark n := by
  rintro a b (z|z) hz
  · exact hs a b z (by intro he; exact hz (by change s.paths.value a b z / 2 = 0; rw [he,zero_div]))
  exact ht a b z (by intro he; exact hz (by change t.paths.value a b z / 2 = 0; rw [he,zero_div]))

theorem carries_passage (hs : s.carries mark n) : s.passage.carries mark (6*n) := by
  have hh : s.side.carries mark (n+(n+n)) :=
    carries_either _ _ (s.carries_mono hs (by omega))
      (carries_append _ _ hs (carries_append _ _ hs hs))
  exact carries_mono _ (carries_append _ _ hh hh) (by omega)

variable {F : I → Kernel V} {j : I} {len : I → ℕ} {w : I → ℝ}
    (h : Chosen X len w F j) (D : ∀ i : Subtype (Retain w len), Itinerary X (F i.val) B)

theorem carries_product (hD : ∀ i, (D i).carries mark n) (ht : t.carries mark l) :
    (product h D t).carries mark (n+n+l) := by
  have hf : (first h D).carries mark n := by
    intro a b z hz
    exact hD z.1 a b z.2 (right_ne_zero_of_mul hz)
  exact carries_append _ _ (carries_append _ _ hf (hD _)) ht

end Itinerary

end LinearCycles.Sampling
end
