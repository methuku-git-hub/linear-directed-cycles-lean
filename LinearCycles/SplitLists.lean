module

public import LinearCycles.NetworkSample

/-! Reassembling the sampled directed lists into complete cuts. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
variable {W : Kernel V} {L B τ : ℝ} {D : Record.Decoder V} {S : Finset V}

def out (S : Finset V) (b : Bool) (i j : V) :=
  (i ∈ S ↔ b = true) ∧ (j ∈ S ↔ ¬b = true)

def cut (Z : Finset V) (W : Kernel V) (S : Finset V) (b : Bool) :=
  line Z W (out S b)

def across (S : Finset V) (i j : V) := ¬(i ∈ S ↔ j ∈ S)

omit [Fintype V] in
theorem sum_lines {α : Type} (J : Finset α) (H : α → V → V → Prop) (G : V → V → Prop)
    (f : Arc V → ℝ)
    (he : ∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → ∀ k ∈ J, H k i j → G i j)
    (hh : ∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → G i j → ∃! k, k ∈ J ∧ H k i j) :
    (∑ k ∈ J, ∑ e ∈ line Z W (H k), f e) = ∑ e ∈ line Z W G, f e := by
  simp only [line,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e ha
  obtain ⟨⟨hi,hj⟩,hw⟩ := (mem_arcs e).mp ha
  split
  next h =>
    obtain ⟨k,⟨hk,hh'⟩,hu⟩ := hh _ hi _ hj hw h
    rw [sum_eq_single_of_mem k hk,ite_eq_left hh']
    exact fun l hl hn => ite_eq_right fun he' => hn (hu l ⟨hl,he'⟩)
  next hn =>
    exact sum_eq_zero fun k hk => ite_eq_right fun h => hn (he _ hi _ hj hw k hk h)

structure Split (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ)
    (Z : Finset V) (W : Kernel V) (S : Finset V)
    (J : Finset (Finset V)) (f : Finset V → Label V F) : Prop where
  exactly : ∀ k ∈ J, ∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → ∀ b : Prop,
      side X r D (10^9*L) Z (f k) b i j ↔
      Near X (10*r) (f k).atSet i ∧ (i ∈ S ↔ b) ∧ (j ∈ S ↔ ¬b)
  unique : ∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → ¬(i ∈ S ↔ j ∈ S) →
    ∃! P, P ∈ J ∧ both X r D (10^9*L) Z (f P) i j

namespace Split
variable {J : Finset (Finset V)} {f : Finset V → Label V F}
  (h : Split X r D L Z W S J f)
include h

theorem covers (k) (hk : k ∈ J) (i) (hi : i ∈ Z) (j) (hj : j ∈ Z) (hw : W i j ≠ 0) :
    both X r D (10^9*L) Z (f k) i j ↔
      Near X (10*r) (f k).atSet i ∧ across S i j := by
  rw [both,h.exactly k hk i hi j hj hw,h.exactly k hk i hi j hj hw,across]
  tauto

theorem totals :
    (∑ k ∈ J, portion (both X r D (10^9*L) Z (f k)) Z W) = portion (across S) Z W := by
  have he := sum_lines (Z := Z) (W := W) J (fun k => both X r D (10^9*L) Z (f k))
    (across S) (fun e => W e.1 e.2)
    (fun i hi j hj hw k hk h' => ((h.covers k hk i hi j hj hw).mp h').2) h.unique
  simpa only [line_sum] using he

theorem direction (b : Bool) (g : Arc V → ℝ) :
    (∑ k ∈ J, ∑ e ∈ piece X r D L Z W (f k) b, g e) = ∑ e ∈ cut Z W S b, g e := by
  apply sum_lines (Z := Z) (W := W) J (fun k => side X r D (10^9*L) Z (f k) (b = true))
    (out S b) g
  · exact fun i hi j hj hw k hk h' => ((h.exactly k hk i hi j hj hw _).mp h').2
  intro i hi j hj hw hb
  have hc : ¬(i ∈ S ↔ j ∈ S) := by unfold out at hb; tauto
  obtain ⟨k,⟨hk,hh⟩,hu⟩ := h.unique i hi j hj hw hc
  have hn := ((h.covers k hk i hi j hj hw).mp hh).1
  refine ⟨k,⟨hk,(h.exactly k hk i hi j hj hw _).mpr ⟨hn,hb⟩⟩,?_⟩
  rintro l ⟨hl,he⟩
  exact hu l ⟨hl,(h.covers l hl i hi j hj hw).mpr
    ⟨((h.exactly l hl i hi j hj hw _).mp he).1,hc⟩⟩

end Split
end LinearCycles.Tests
end
