module

public import LinearCycles.ReturnWeights
public import LinearCycles.Levels

/-! A vertex in a chosen walk is either fixed or belongs to one selected unreserved list. Any visit to a fixed vertex of any turn has a lower bound on its charge. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V : Type} {m : ℕ} {i j : Fin m} {a b k r d : ℕ} {v : V} {δ x y : ℝ}
namespace Returns

structure Labels (V : Type) (m : ℕ) where
  fixed : Fin m → V → Prop
  chosen : Fin m → ℕ → V → Prop
  unique : ∀ i j a b v, chosen i a v → chosen j b v → i = j ∧ a = b
  separate : ∀ i j v, fixed i v → fixed j v → i = j ∨ finRotate m i = j ∨ finRotate m j = i
  avoids : ∀ i j a v, chosen i a v → fixed j v → i = j ∨ finRotate m i = j ∨ finRotate m j = i

namespace Labels
variable {L : Labels V m} {P Q : ℕ → Prop}

structure Visit (L : Labels V m) (δ : ℝ) (i : Fin m) (P : ℕ → Prop) (v : V) (x : ℝ) : Prop where
  source : L.fixed i v ∨ ∃ a, P a ∧ L.chosen i a v
  paid : ∀ j, L.fixed j v → δ ≤ x

theorem Visit.mono (h : L.Visit δ i P v x) (hp : ∀ a, P a → Q a) (hx : x ≤ y) :
    L.Visit δ i Q v y := by
  refine ⟨h.source.imp_right ?_,fun j hj => (h.paid j hj).trans hx⟩
  rintro ⟨a,ha,hh⟩
  exact ⟨a,hp _ ha,hh⟩

theorem Visit.near (h : L.Visit δ i P v x) (g : L.Visit δ j Q v y) :
    i = j ∨ finRotate m i = j ∨ finRotate m j = i := by
  rcases h.source with hf|⟨a,_,ha⟩ <;> rcases g.source with hg|⟨b,_,hb⟩
  · exact L.separate _ _ _ hf hg
  · rcases L.avoids _ _ _ _ hb hf with he|he|he
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr he)
    exact Or.inr (Or.inl he)
  · exact L.avoids _ _ _ _ ha hg
  exact Or.inl (L.unique _ _ _ _ _ ha hb).1

theorem Visit.common (h : L.Visit δ i P v x) (g : L.Visit δ j Q v y)
    (hd : ∀ k, P k → Q k → i = j → False) : ∃ l, L.fixed l v := by
  rcases h.source with hf|⟨a,h₁,ha⟩
  · exact ⟨i,hf⟩
  rcases g.source with hg|⟨b,h₂,hb⟩
  · exact ⟨j,hg⟩
  obtain ⟨he,rfl⟩ := L.unique _ _ _ _ _ ha hb
  exact (hd _ h₁ h₂ he).elim

theorem Visit.both (h : L.Visit δ i P v x) (g : L.Visit δ j Q v y)
    (hd : ∀ k, P k → Q k → i = j → False) : δ ≤ x ∧ δ ≤ y := by
  obtain ⟨l,hl⟩ := h.common g hd
  exact ⟨h.paid l hl,g.paid l hl⟩

end Labels

end Returns
end LinearCycles.Sampling
end
