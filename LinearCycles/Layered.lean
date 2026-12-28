module

public import DirectedCycles.LayerCycleLength
public import Mathlib.GroupTheory.Perm.Fin

/-!
Theorem 1.1(i). Represent the four symbols by the Klein four-group.
A vertex ((l,a),i) represents the pair (a,a+step i) in layer l.
Reversal keeps the difference i since all three differences have order two.
-/

@[expose] public section
open DirectedCycles Equiv Equiv.Perm

namespace LinearCycles.Layered

abbrev Symbol := Fin 2 × Fin 2
abbrev Label := Fin 3
abbrev Vertex (m : ℕ) := (ZMod m × Symbol) × Label

def step : Label → Symbol := ![(1,0), (0,1), (1,1)]

def graph (m : ℕ) : Digraph (Vertex m) := fun x y =>
  y.1.1 = x.1.1 + 1 ∧ y.1.2 = x.1.2 + step x.2 ∧ y.2 ≠ x.2

theorem step_spec (a : Symbol) :
    Function.Injective (fun i => a + step i) ∧ ∀ b : Symbol, b ≠ a ↔ ∃ i, b = a + step i := by
  revert a
  unfold Function.Injective
  decide

private theorem step_ne : ∀ a : Symbol, ∀ i : Label, a ≠ a + step i := by decide

theorem loopless (m : ℕ) : Loopless (graph m) := fun _ h => h.2.2 rfl

private def spin (k : Label) (a : Symbol) : Symbol :=
  if k = 0 then a else if k = 1 then (a.2, a.1+a.2) else (a.1+a.2, a.1)

private theorem spin_inj : ∀ k, Function.Injective (spin k) := by
  unfold Function.Injective
  decide

private theorem spin_step : ∀ (k i : Label) (a : Symbol),
    spin k (a + step i) = spin k a + step (i+k) := by decide

variable {m : ℕ}

private noncomputable def move (t : ZMod m) (b : Symbol) (k : Label) : Automorphism (graph m) where
  toEquiv := ((Equiv.addRight t).prodCongr
    ((Equiv.ofBijective (spin k) (Finite.injective_iff_bijective.mp (spin_inj k))).trans
      (Equiv.addRight b))).prodCongr (Equiv.addRight k)
  map_arc := by
    rintro ⟨⟨l,a⟩,i⟩ ⟨⟨l',a'⟩,i'⟩
    change (l'+t = l+t+1 ∧ spin k a'+b = spin k a+b + step (i+k) ∧ i'+k ≠ i+k) ↔
      (l' = l+1 ∧ a' = a + step i ∧ i' ≠ i)
    rw [add_right_comm l t, add_right_comm (spin k a) b, ← spin_step]
    simp only [add_left_inj, (spin_inj k).eq_iff, ne_eq]

theorem transitive (m : ℕ) : VertexTransitive (graph m) := by
  rintro ⟨⟨l,a⟩,i⟩ ⟨⟨l',a'⟩,i'⟩
  refine ⟨move (l'-l) (a'-spin (i'-i) a) (i'-i), ?_⟩
  change ((l+(l'-l),spin (i'-i) a + (a'-spin (i'-i) a)),i+(i'-i)) = ((l',a'),i')
  simp only [add_sub_cancel]

private theorem canTurn (l : ZMod m) (a : Symbol) (i j : Label) :
    Relation.ReflTransGen (fun u v => graph m u v ∨ graph m v u) ((l,a),i) ((l,a),j) := by
  obtain ⟨k, hi, hj⟩ := (show ∀ i j : Label, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  let u : Vertex m := ((l-1, a-step k), k)
  have h : graph m u ((l,a),i) := ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm, hi⟩
  have h' : graph m u ((l,a),j) := ⟨h.1, h.2.1, hj⟩
  have hp : Relation.ReflTransGen (fun x y => graph m x y ∨ graph m y x) ((l,a),i) u :=
    Relation.ReflTransGen.single (Or.inr h)
  exact hp.tail (Or.inl h')

private theorem across (l : ZMod m) (a b : Symbol) (i j : Label) (hab : b ≠ a) :
    Relation.ReflTransGen (fun u v => graph m u v ∨ graph m v u) ((l,a),i) ((l+1,b),j) := by
  obtain ⟨k,hk⟩ := ((step_spec a).2 b).mp hab
  obtain ⟨t,ht⟩ := (show ∀ k : Label, ∃ t, t ≠ k by decide) k
  have he : graph m ((l,a),k) ((l+1,b),t) := ⟨rfl,hk,ht⟩
  exact ((canTurn l a i k).tail (Or.inl he)).trans (canTurn (l+1) b t j)

private theorem sameLayer (l : ZMod m) (a b : Symbol) (i j : Label) :
    Relation.ReflTransGen (fun u v => graph m u v ∨ graph m v u) ((l,a),i) ((l,b),j) := by
  obtain ⟨c,hc,hc'⟩ := (show ∀ a b : Symbol, ∃ c, a ≠ c ∧ b ≠ c by decide) a b
  obtain ⟨k,hk⟩ := ((step_spec c).2 a).mp hc
  obtain ⟨r,hr⟩ := (show ∀ k : Label, ∃ r, r ≠ k by decide) k
  have he : graph m ((l-1,c),k) ((l,a),r) := ⟨(sub_add_cancel _ _).symm,hk,hr⟩
  have hp := across (l-1) c b k j hc'
  rw [sub_add_cancel] at hp
  exact ((canTurn l a i r).tail (Or.inr he)).trans hp

theorem connected (m : ℕ) [NeZero m] : Connected (graph m) := by
  rintro ⟨⟨l,a⟩,i⟩ ⟨⟨l',b⟩,j⟩
  have go : ∀ n : ℕ,
      Relation.ReflTransGen (fun u v => graph m u v ∨ graph m v u) ((l,a),i) ((l+(n : ZMod m),b),j) := by
    intro n
    induction n with
    | zero => simpa using sameLayer l a b i j
    | succ n ih =>
      obtain ⟨c,hc⟩ := (show ∀ b : Symbol, ∃ c, c ≠ b by decide) b
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans ((across (l+(n : ZMod m)) b c j j hc).trans (sameLayer _ c b j j))
  simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using go (l'-l).val

theorem card (m : ℕ) [NeZero m] : Fintype.card (Vertex m) = 12*m := by
  simp only [Vertex, Symbol, Label, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

end LinearCycles.Layered
