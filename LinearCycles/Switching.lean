module

public import LinearCycles.Lopsided
public import LinearCycles.TourOrder

/-! Switching one prescribed image in a family of permutations. Newly
satisfied prescriptions must touch the switched row or its old column. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type}

def sends (B : Finset (E × E)) (π : Perm E) : Prop := ∀ p ∈ B, π p.1 = p.2

def touches (p q : E × E) := p.1 = q.1 ∨ p.2 = q.2

def switches (S : Finset (Perm E)) {V : Type} (src : E → V) (p : E × E) : Prop :=
  ∀ π ∈ S, π p.1 = p.2 → ∀ y, src y = src p.2 → swap p.2 y * π ∈ S

theorem switch_count (S : Finset (Perm E)) (p : E × E)
    (Y : Finset E) (h : ∀ π ∈ S, π p.1 = p.2 → ∀ y ∈ Y, swap p.2 y * π ∈ S) :
    (S.filter fun π => π p.1 = p.2).card * Y.card ≤ S.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => swap p.2 z.2 * z.1)
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact h z.1 (mem_filter.mp ha).1 (mem_filter.mp ha).2 _ hb
  intro z hz w hw he
  obtain ⟨ha,_⟩ := mem_product.mp hz
  obtain ⟨hb,_⟩ := mem_product.mp hw
  have e := congrArg (fun σ : Perm E => σ p.1) he
  change (swap p.2 z.2 * z.1) p.1 = (swap p.2 w.2 * w.1) p.1 at e
  rw [Perm.mul_apply,Perm.mul_apply,(mem_filter.mp ha).2,(mem_filter.mp hb).2,
    swap_apply_left,swap_apply_left] at e
  change swap p.2 z.2 * z.1 = swap p.2 w.2 * w.1 at he
  rw [e] at he
  exact Prod.ext (mul_left_cancel he) e

theorem sends_switch (B : Finset (E × E)) {π : Perm E} (h : sends B π)
    {p : E × E} (y : E) (hy : y ∉ B.image Prod.snd) (hp : p.2 ∉ B.image Prod.snd) :
    sends B (swap p.2 y * π) := by
  intro q hq
  rw [Perm.mul_apply,h q hq]
  exact swap_apply_of_ne_of_ne
    (fun he => hp (he ▸ mem_image_of_mem Prod.snd hq))
    (fun he => hy (he ▸ mem_image_of_mem Prod.snd hq))

theorem avoids_switch (B : Finset (E × E)) {π : Perm E} (h : ¬ sends B π)
    {p : E × E} (hp : π p.1 = p.2) (y : E) (ht : ∀ q ∈ B, ¬ touches p q) :
    ¬ sends B (swap p.2 y * π) := by
  intro he
  apply h
  intro q hq
  have hf := he q hq
  rw [Perm.mul_apply] at hf
  have hx : π q.1 ≠ p.2 :=
    fun e => ht q hq (Or.inl (π.injective (hp.trans e.symm)))
  have hy : π q.1 ≠ y := by
    intro e
    rw [e,swap_apply_right] at hf
    exact ht q hq (Or.inr hf)
  rwa [swap_apply_of_ne_of_ne hx hy] at hf

variable [Fintype E] {V : Type} (src : E → V)

def exits (v : V) := univ.filter fun j => src j = v

theorem pattern_bound (S : Finset (Perm E)) (t : ℕ) (B : Finset (E × E))
    (hs : ∀ p ∈ B, switches S src p)
    (hm : ∀ p ∈ B, t + B.card ≤ (exits src (src p.2)).card + 1) :
    (S.filter (sends B)).card * t ^ B.card ≤ S.card := by
  induction B using Finset.induction_on with
  | empty => simp; exact card_filter_le _ _
  | @insert p B hp ih =>
    simp only [card_insert_of_notMem hp] at hm ⊢
    refine le_trans (b := (S.filter (sends B)).card * t ^ B.card) ?_
      (ih (fun q hq => hs q (mem_insert_of_mem hq))
        (fun q hq => by have := hm q (mem_insert_of_mem hq); omega))
    rw [pow_succ',← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    by_cases h : (S.filter (sends (insert p B))).Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨π,hπ⟩ := h
    have hx := (mem_filter.mp hπ).2
    have ho : p.2 ∉ B.image Prod.snd := by
      intro hh
      obtain ⟨q,hq,e⟩ := mem_image.mp hh
      have hq' := hx q (mem_insert_of_mem hq)
      have he := π.injective ((hq'.trans e).trans (hx p (mem_insert_self _ _)).symm)
      exact hp ((Prod.ext he e : q = p) ▸ hq)
    let Y := exits src (src p.2) \ B.image Prod.snd
    have ht : t ≤ Y.card := by
      have hi := hm p (mem_insert_self _ _)
      have hj : (exits src (src p.2)).card ≤ Y.card + (B.image Prod.snd).card :=
        card_le_card_sdiff_add_card
      have hk : (B.image Prod.snd).card ≤ B.card := card_image_le
      omega
    have he : S.filter (sends (insert p B)) =
        (S.filter (sends B)).filter (fun σ => σ p.1 = p.2) := by
      ext σ; simp only [mem_filter,sends,forall_mem_insert]; tauto
    rw [he]
    refine (Nat.mul_le_mul_left _ ht).trans (switch_count _ p Y ?_)
    intro σ hσ hσ' y hy
    obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hσ
    exact mem_filter.mpr ⟨hs p (mem_insert_self _ _) σ h₁ hσ' y (mem_filter.mp hy₁).2,
      sends_switch _ h₂ y hy₂ ho⟩

end LinearCycles.Tour
end
