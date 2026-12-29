module

public import LinearCycles.ResidualPayment
public import LinearCycles.PinnedTail

/-! Fix one incident arc. Each other arc can feature in two ordered turns. Distinct partners use disjoint remaining coordinates, including their turn seeds. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}
variable (b : Arc V) {t : Turn V}

def via (q : Turn V) : Finset (Arc V) := {opposite b q}

def touched (q : Turn V) : Finset (Coordinate V) :=
  if b ∈ ends q then coordinates q else ∅

omit [Fintype V] in
theorem via_cases (hq : b ∈ ends q) :
    q = (b,opposite b q) ∨ q = (opposite b q,b) := by
  rcases ends_pair q b |>.mp hq with rfl|rfl
  · left; simp [opposite]
  by_cases h : q.1 = q.2
  · left; simp [opposite,h]; exact Prod.ext h rfl
  right; simp [opposite,h]

omit [Fintype V] in
theorem via_disjoint (q t : Turn V) (h : Disjoint (via b q) (via b t)) :
    Disjoint ((touched b q).erase (.inl b)) ((touched b t).erase (.inl b)) := by
  have hn : opposite b q ≠ opposite b t := by simpa [via] using h
  by_cases hq : b ∈ ends q
  · by_cases ht : b ∈ ends t
    · have hne : q ≠ t := fun he => hn (congrArg (opposite b) he)
      rw [touched,touched,ite_eq_left hq,ite_eq_left ht]
      have he (y : Turn V) (hy : b ∈ ends y) (k : Arc V) (hk : k ≠ b) (hi : k ∈ ends y) :
          k = opposite b y := by
        rw [ends_pair] at hy hi
        unfold opposite
        split <;> grind
      apply disjoint_left.mpr
      rintro (k|u) hk hk'
      · apply hn
        have ha : k ≠ b := fun h => (mem_erase.mp hk).1 (congrArg Sum.inl h)
        exact (he q hq k ha (by simpa [ends,coordinates] using (mem_erase.mp hk).2)).symm.trans
          (he t ht k ha (by simpa [ends,coordinates] using (mem_erase.mp hk').2))
      simp [coordinates] at hk hk'
      exact hne (hk.symm.trans hk')
    simp [touched,ht]
  simp [touched,hq]

theorem via_cap (f : Turn V → ℝ) (hL : 0 ≤ L) (hf : ∀ q, f q ≤ L)
    (he : ∀ q, b ∉ ends q → f q = 0) (q : Turn V) :
    ∑ t with ¬Disjoint (via b q) (via b t), f t ≤ 2*L := by
  let M := univ.filter fun t => ¬Disjoint (via b q) (via b t)
  have h : M.filter (fun t => b ∈ ends t) ⊆ {(b,opposite b q),(opposite b q,b)} := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    have ho : opposite b q = opposite b t := by simpa [via] using (mem_filter.mp h₁).2
    simpa only [mem_insert,mem_singleton,ho] using via_cases b h₂
  rw [← sum_filter_of_ne (s := M) (p := fun t => b ∈ ends t) (fun t _ hn =>
    by_contra fun h => hn (he t h))]
  refine (sum_le_sum fun t _ => hf t).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card h).trans ((card_insert_le _ _).trans (by simp : _ ≤ 2))) hL

end LinearCycles.Sampling
end
