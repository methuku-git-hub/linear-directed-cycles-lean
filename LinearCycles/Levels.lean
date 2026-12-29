module

public import LinearCycles.Marks

/-! For each vertex record every level at which it can occur. A permitted edge runs within one level. If all levels at a vertex differ by at most b, a simple path joining the extremes has at least one edge per b levels. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Finset
open scoped Classical

variable {V : Type} {X : Digraph V} {x y z : V} {m k r b : ℕ}

def Levels (V : Type) := V → ℕ → Prop

namespace Levels
instance : CoeFun (Levels V) (fun _ => V → ℕ → Prop) := ⟨fun S => S⟩
variable (S : Levels V)

def vertices : Set V := {v | ∃ a, S v a}
def edge (X : Digraph V) : Digraph V := fun u v => X u v ∧ ∃ a, S u a ∧ S v a
def link (X : Digraph V) (x y : V) := x ∈ S.vertices ∧ Reachable (S.edge X) x y

structure Protected (before after : Set V) (r b : ℕ) : Prop where
  initial : ∀ v ∈ before, ∀ a, S v a → a = 0
  terminal : ∀ v ∈ after, ∀ a, S v a → a = r
  closed : ∀ v a c, S v a → S v c → c ≤ a + b

variable {S} {T : Levels V}

theorem link.mono (h : S.link X x y) (he : ∀ u a, S u a → T u a) : T.link X x y := by
  obtain ⟨⟨a,ha⟩,hp⟩ := h
  refine ⟨⟨a,he _ _ ha⟩,?_⟩
  induction hp with
  | refl => exact .refl
  | tail _ he' ih =>
    obtain ⟨hu,d,hv,hw⟩ := he'
    exact .tail ih ⟨hu,d,he _ _ hv,he _ _ hw⟩

theorem link.trans (h : S.link X x y) (g : S.link X y z) : S.link X x z :=
  ⟨h.1,Relation.ReflTransGen.trans h.2 g.2⟩

theorem piece (h : S.link X x y) : ∃ l, Piece (S.edge X) S.vertices x y l := by
  obtain ⟨p⟩ := simplePath_of_reachable h.2
  refine ⟨p.vertices,p.nodup,p.head,p.last,p.chain,?_⟩
  obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp p.head
  have hc := p.chain
  rw [he] at hc ⊢
  have hh : ∀ (t : List V) (u : V), u ∈ S.vertices → (u::t).IsChain (S.edge X) →
      ∀ v ∈ u::t, v ∈ S.vertices := by
    intro l
    induction l with
    | nil => intro u hu _ v hv; simpa [List.mem_singleton.mp hv] using hu
    | cons a l ih =>
      intro u hu h' v hv
      rw [List.isChain_cons_cons] at h'
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      obtain ⟨d,_,hd⟩ := h'.1.2
      exact ih a ⟨d,hd⟩ h'.2 _ hv
  exact hh t x h.1 hc

variable {before after : Set V} (h : S.Protected before after r b)
include h

theorem Protected.distance {t : List V} (hc : (x::t).IsChain (S.edge X))
    (hl : (x::t).getLast? = some y) (hy : y ∈ after) (hx : S x k) :
    r ≤ k + (b+1)*t.length := by
  induction t generalizing x k with
  | nil =>
    have he : x = y := by simpa using hl
    rw [h.terminal x (he.symm ▸ hy) k hx]
    omega
  | cons a t ih =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨i,hu,hv⟩ := hc.1.2
    have hi := h.closed x k i hx hu
    have ht := ih hc.2 (by simpa using hl) hv
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem Protected.contribution (hx : x ∈ before) (hy : y ∈ after)
    {l : List V} (p : Piece (S.edge X) S.vertices x y l) :
    r ≤ (b+1)*l.dropLast.length := by
  obtain ⟨k,hk⟩ := p.start
  obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp p.head
  have hc := p.chain
  have hl := p.last
  rw [he] at hc hl ⊢
  simpa only [h.initial x hx k hk,zero_add,List.length_dropLast,List.length_cons,
    Nat.add_sub_cancel] using h.distance hc hl hy hk

end Levels

end LinearCycles
end
