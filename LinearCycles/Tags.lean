module

public import LinearCycles.PartLabel
public import LinearCycles.LocationCount

/-! Recording the local data at each of a fixed set of locations. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}
variable {F : ℕ}

omit [Fintype V] in
theorem label_ext (A A' : Label V F) (h₁ : A.atSet = A'.atSet) (h₂ : A.code = A'.code)
    (h₃ : A.high = A'.high) (h₄ : A.color = A'.color) : A = A' := by
  cases A; cases A'; congr

noncomputable instance : Fintype (Label V F) :=
  Fintype.ofInjective (fun A => (A.atSet,A.code,A.high,A.color)) (by
    intro A A' he
    simp only [Prod.mk.injEq] at he
    exact label_ext A A' he.1 he.2.1 he.2.2.1 he.2.2.2)

abbrev Tag (V : Type) (F : ℕ) := Bool × Bool × Option (Record.Token V F)

def tag (A : Label V F) (a : V) : Tag V F :=
  (decide (a ∈ A.high),decide (a ∈ A.color),A.code a)

def someOr {α : Type} (U : Finset α) : Finset (Option α) := insert none (U.image some)

theorem some_count {α : Type} (U : Finset α) : (someOr U).card ≤ U.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add card_image_le (le_refl 1))

theorem none_allowed {α : Type} (U : Finset α) : none ∈ someOr U := mem_insert_self _ _

theorem some_allowed {α : Type} {U : Finset α} {x : α} (h : x ∈ U) : some x ∈ someOr U :=
  mem_insert_of_mem (mem_image_of_mem _ h)

def menu (X : Digraph V) (r F : ℕ) (a : V) : Finset (Tag V F) :=
  univ ×ˢ (univ ×ˢ someOr (univ ×ˢ (univ ×ˢ someOr (around X (3*r) a))))

theorem tag_allowed {A : Label V F} (h : Local X r A) (a : V) : tag A a ∈ menu X r F a := by
  refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,?_⟩⟩
  change A.code a ∈ someOr _
  cases he : A.code a with
  | none => exact none_allowed _
  | some y =>
    obtain ⟨l,b,o⟩ := y
    refine some_allowed (mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,?_⟩⟩)
    cases o with
    | none => exact none_allowed _
    | some j => exact some_allowed (h.token _ _ _ _ he)

theorem tag_count (F : ℕ) (a : V) (hm : (around X (3*r) a).card ≤ F) :
    (menu X r F a).card ≤ 4*((F+1)*(2*(F+1))+1) := by
  unfold menu
  rw [card_product,card_product,card_univ,Fintype.card_bool,← mul_assoc]
  refine Nat.mul_le_mul_left 4 ((some_count _).trans (Nat.add_le_add ?_ (le_refl 1)))
  rw [card_product,card_product,card_univ,card_univ,Fintype.card_fin,Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((some_count _).trans (Nat.add_le_add hm (le_refl 1))))

theorem tag_unique {A A' : Label V F} (h : Local X r A) (h' : Local X r A')
    (he : A.atSet = A'.atSet)
    (ht : ∀ a ∈ A.atSet, tag A a = tag A' a) : A = A' := by
  have hc (a : V) : tag A a = tag A' a := by
    by_cases ha : a ∈ A.atSet
    · exact ht a ha
    have ha' : a ∉ A'.atSet := he ▸ ha
    have e : A.code a = none := by
      by_contra hn
      exact ha (h.loc (mem_filter.mpr ⟨mem_univ _,hn⟩))
    have e' : A'.code a = none := by
      by_contra hn
      exact ha' (h'.loc (mem_filter.mpr ⟨mem_univ _,hn⟩))
    simp [tag,e,e',show a ∉ A.high from fun m => ha (h.high m),
      show a ∉ A'.high from fun m => ha' (h'.high m),
      show a ∉ A.color from fun m => ha (h.color m),
      show a ∉ A'.color from fun m => ha' (h'.color m)]
  refine label_ext A A' he (funext fun a => congrArg (fun p => p.2.2) (hc a)) ?_ ?_
  · ext a; simpa [tag] using congrArg Prod.fst (hc a)
  ext a; simpa [tag] using congrArg (fun p => p.2.1) (hc a)

end LinearCycles.Region
end
