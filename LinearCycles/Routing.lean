module

public import LinearCycles.TourOrder
public import LinearCycles.Trimming

/-! From a compatible assignment to a simple directed cycle. The centers
and the vertices of the original graph may belong to different types. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]
open DirectedCycles

variable {V X : Type} (src dst : E → V) (D : Digraph X)
  (point : E → X) (sites : E → E → Set X)

def Available (i j : E) :=
  ∀ a, Near src 2 j a → i ≠ a ∧ ∃ l, Piece D (sites i a) (point i) (point a) l

def Conflict (i j k l : E) :=
  ∃ a b, Near src 2 j a ∧ Near src 2 l b ∧ i ≠ k ∧ a ≠ k ∧ i ≠ b ∧ a ≠ b ∧
    ∃ v ∈ sites i a, v ∈ sites k b

theorem route (hE : 4 ≤ Fintype.card E)
    (hc : Crosses src dst) (π : Perm E) (hπ : ∀ i, src (π i) = dst i)
    (ha : ∀ i, Available src D point sites i (π i))
    (hf : ∀ i k, i ≠ k → ¬Conflict src sites i (π i) k (π k)) :
    ∃ C : Cycle D, Fintype.card E ≤ C.length := by
  obtain ⟨e,he⟩ := euler src dst (by omega) π hπ hc
  let r := finRotate (Fintype.card E)
  let S := fun i => sites (e i) (e (r i))
  have h (i : Fin (Fintype.card E)) :
      ∃ l, Piece D (S i) (point (e i)) (point (e (r i))) l := (ha (e i) _ (he i).2).2
  choose L hL using h
  have hs : Separated S := by
    intro i j v hvi hvj
    by_contra! hn
    have hij := e.injective.ne hn.1
    exact hf _ _ hij ⟨e (r i),e (r j),(he i).2,(he j).2,hij,
      e.injective.ne hn.2.1,e.injective.ne (Ne.symm hn.2.2),
      e.injective.ne (r.injective.ne hn.1),v,hvi,hvj⟩
  obtain ⟨C,_,_,_,_,_,hl,_⟩ :=
    trim hE D (fun _ => D) S (fun _ _ _ => id) hs ⟨point ∘ e,L,hL⟩
  exact ⟨C,hl⟩

end LinearCycles.Tour
end
