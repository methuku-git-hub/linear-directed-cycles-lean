module

public import LinearCycles.ThreeAlarms

/-! Testing the lists through each center controls the overshoot from the last batch of deletions. Every witness is small in each role. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}
variable (w : Wiring src m₀)
variable {L : Type} {J : L → Finset E} {t : L → ℝ}

def tiny (D : ℝ) := D/10^24

structure Degree (src dst : E → V) (m₀ : E → Prop) (D : ℝ) : Prop where
  pos : 0 < D
  lower : ∀ b v, (fiber src dst b v).Nonempty →
    9/10*D ≤ (((fiber src dst b v).filter m₀).card:ℝ)
  upper : ∀ b v, ((fiber src dst b v).card:ℝ) ≤ 22/10*D

structure Covers (src dst : E → V) (J : L → Finset E) (t : L → ℝ) (D : ℝ) : Prop where
  pos : ∀ l, 0 < t l
  cover : ∀ b v, (fiber src dst b v).Nonempty → ∃ l,
    fiber src dst b v ⊆ J l ∧ t l ≤ 3*D/(2*10^12)

def LocalSize (src dst : E → V) (D : ℝ) (W : Finset E) :=
  ∀ b v, ((W ∩ fiber src dst b v).card:ℝ) ≤ 2*D/10^12

def Witness (src dst : E → V) (J : L → Finset E) (t : L → ℝ) (D : ℝ) (l : L) (W : Finset E) :=
  Rooted (adjacent src dst) (J l) W ∧ t l ≤ (W.card:ℝ) ∧ LocalSize src dst D W

theorem Covers.local_size (h : Covers src dst J t D) (hd : 0 ≤ D)
    (hu : Under J (fun l => t l + 2*tiny D) W) : LocalSize src dst D W := by
  intro b v
  by_cases he : (fiber src dst b v).Nonempty
  · obtain ⟨l,h₁,h₂⟩ := h.cover b v he
    have hh := (Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl W) h₁))).trans_lt
      (hu l)
    unfold tiny at hh
    linarith
  rw [not_nonempty_iff_eq_empty.mp he]
  simp
  positivity

theorem Degree.small (h : Degree src dst m₀ D) (hs : LocalSize src dst D W) :
    Wiring.Small src m₀ W := by
  intro v
  let U := (W.filter m₀).filter fun x => src x = v
  have hu : U ⊆ W ∩ fiber src dst true v := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hx).1,mem_fiber.mpr he⟩
  by_cases he : U.Nonempty
  · have ha := h.lower true v (he.mono (hu.trans inter_subset_right))
    have hh : (fiber src dst true v).filter m₀ = primary src m₀ v := by
      ext; simp [port]
    rw [hh] at ha
    have hb := (Nat.cast_le.mpr (card_le_card hu)).trans (hs true v)
    change 10^9*U.card ≤ _
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith [h.pos]
  change 10^9*U.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp he]

end LinearCycles.Cascade
end
