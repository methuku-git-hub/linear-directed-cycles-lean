module

public import LinearCycles.Sampling
public import LinearCycles.Overlap

/-! Dependency counts for sampling tests with two local indices. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Finset Law
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V}

omit [Fintype V] in
theorem underlying_vt (h : VertexTransitive X) : VertexTransitive (undirected X) := by
  intro a b
  obtain ⟨g,hg⟩ := h a b
  exact ⟨⟨g.toEquiv,fun x y => or_congr (g.map_arc x y) (g.map_arc y x)⟩,hg⟩

omit [Fintype V] in
theorem reverse_underlying {r : ℕ} {x y : V} (h : ReachWithin (undirected X) r x y) :
    ReachWithin (undirected X) r y x := by
  rw [← relationBall_iff_reachWithin] at h
  induction r generalizing y with
  | zero =>
    change y = x at h
    subst y
    exact .refl _ _
  | succ r ih =>
    obtain ⟨z,hz,e⟩ := h
    rcases e with rfl|h
    · exact (ih hz).mono (by omega)
    have he : undirected X y z := Or.symm h
    rw [add_comm]
    exact (ReachWithin.arc he).trans (ih hz)

def around (X : Digraph V) (r : ℕ) (x : V) := ball (undirected X) r x

@[simp] theorem mem_around {x y : V} {r : ℕ} :
    y ∈ around X r x ↔ ReachWithin (undirected X) r x y := by
  rw [around,mem_ball,relationBall_iff_reachWithin]

def Accurate (Z : Finset V) (B t : ℝ) (w : V → ℝ) :=
  |B*(∑ i ∈ Z, w i) - ∑ i, w i| ≤ t

theorem local_sample (hx : VertexTransitive X) (e : V) (r : ℕ)
    {m : ℕ} (w : Fin m → V → V → V → ℝ)
    (hd : ∀ k a b v, w k a b v ≠ 0 → b ∈ around X r a ∧ v ∈ around X r a)
    (h₀ : ∀ k a b v, 0 ≤ w k a b v) (hs : ∀ k a b, ∑ v, w k a b v ≤ 2)
    {B ρ t : ℝ} (hb : 1 ≤ B) (hr : 0 < ρ) (hm : ∀ k a b v, w k a b v ≤ ρ)
    (ht : 0 < t) (h₁ : sampleTail B ρ t ≤ 1/48)
    (h₂ : m * ((around X (2*r) e).card : ℝ) * (around X r e).card * sampleTail B ρ t ≤ 1/4) :
    ∃ Z : Finset V, ∀ k a b, Accurate Z B t (w k a b) := by
  let S := fun k : Fin m × V × V =>
    if k.2.2 ∈ around X r k.2.1 then around X r k.2.1 else ∅
  let T := fun x => (around X (2*r) x).biUnion fun y => ({y} : Finset V) ×ˢ around X r y
  let N := fun k : Fin m × V × V => (univ : Finset (Fin m)) ×ˢ T k.2.1
  have hn (i j : Fin m × V × V) (_ : j ≠ i) (h : j ∉ N i) : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro v hi hj
    have h₃ (k : Fin m × V × V) (h : v ∈ S k) :
        k.2.2 ∈ around X r k.2.1 ∧ ReachWithin (undirected X) r k.2.1 v := by
      unfold S at h
      split at h
      next he => exact ⟨he,mem_around.mp h⟩
      simp at h
    have he := (h₃ i hi).2.trans (reverse_underlying (h₃ j hj).2)
    apply h
    exact mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨j.2.1,
      mem_around.mpr (by rw [two_mul]; exact he),
      mem_product.mpr ⟨mem_singleton_self _,(h₃ j hj).1⟩⟩⟩
  have hcard (x : V) (l : ℕ) : (around X l x).card = (around X l e).card :=
    ball_rows (underlying_vt hx) l x e
  have hN (k : Fin m × V × V) :
      (N k).card * sampleTail B ρ t ≤ 1/4 := by
    have hc : (T k.2.1).card ≤ (around X (2*r) e).card * (around X r e).card := by
      refine card_biUnion_le.trans ?_
      simp only [card_product,card_singleton,one_mul]
      rw [sum_congr rfl (fun y _ => hcard y r),sum_const,smul_eq_mul,hcard _ (2*r)]
    have he : (N k).card ≤ m * (around X (2*r) e).card * (around X r e).card := by
      unfold N
      rw [card_product,card_univ,Fintype.card_fin,mul_assoc]
      exact Nat.mul_le_mul_left _ hc
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast he :
      ((N k).card : ℝ) ≤ m * ((around X (2*r) e).card : ℝ) * (around X r e).card)
      (by unfold sampleTail; positivity)).trans h₂
  have hd' (k : Fin m × V × V) (v : V) (h : v ∉ S k) :
      w k.1 k.2.1 k.2.2 v = 0 := by
    by_contra he
    obtain ⟨hb,hv⟩ := hd _ _ _ _ he
    exact h (by simpa only [S,ite_eq_left hb] using hv)
  obtain ⟨Z,hZ⟩ := sample S N hn (fun k => w k.1 k.2.1 k.2.2) hd'
    (fun _ _ => h₀ _ _ _ _) (fun _ => hs _ _ _) hb hr (fun _ _ => hm _ _ _ _) ht h₁ hN
  exact ⟨Z,fun k a b => hZ (k,a,b)⟩

end LinearCycles
end
