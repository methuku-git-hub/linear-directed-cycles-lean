module

public import LinearCycles.SavedHit

/-! Coordinates for the free stretch, the intervening word and the future. Removing the artificial tags leaves the subword endpoints and the internal free tax unchanged. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}

variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}
variable {K₁ K₂ : Kernel V} {q₀ : ℕ} {o v₀ y₀ : V}
variable {J : p.sizes} {z' : List (Letters X p)}

omit [Fintype T] in
theorem set_drop {A : Type} (x : List (A × T)) (t : T) (i : ℕ) :
    (setTag t x).drop i = setTag t (x.drop i) := by
  induction x using List.reverseRecOn with
  | nil => simp [setTag]
  | append_singleton x a _ =>
    rcases a with ⟨b,u⟩
    by_cases hi : i ≤ x.length
    · rw [setTag_end,List.drop_append_of_le_length hi,List.drop_append_of_le_length hi,setTag_end]
    rw [setTag_end,List.drop_eq_nil_of_le (by simp; omega),List.drop_eq_nil_of_le (by simp; omega)]
    rfl

omit [Fintype V] in
@[simp] theorem joined_length (J : p.sizes) (x r : List (Letters X p)) :
    (joinedWord J x r).length = x.length+r.length := by simp [joinedWord]

omit [Fintype V] in
theorem free_part (J : p.sizes) (x r y : List (Letters X p)) (j : ℕ) :
    part (joinedWord J x r ++ y) j x.length = setTag (some J) (x.drop j) := by
  rw [part,List.take_append_of_le_length (by simp),joinedWord,
    List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),set_drop]

omit [Fintype V] in
theorem future_part (J : p.sizes) (x r y : List (Letters X p)) (hn : x.length+r.length ≤ N) :
    part (joinedWord J x r ++ y) (x.length+r.length) N = y.take (N-(x.length+r.length)) := by
  rw [← joined_length J x r] at hn ⊢
  rw [part,List.take_append,List.take_of_length_le hn,List.drop_left]

omit [Fintype V] in
theorem earlier_part (J : p.sizes) (x r y : List (Letters X p)) (hn : x.length+r.length ≤ N)
    (hj : j ≤ x.length) :
    part (joinedWord J x r ++ y) j N =
      joinedWord J (x.drop j) r ++ y.take (N-(x.length+r.length)) := by
  have he : (joinedWord J x r).length ≤ N := by simpa using hn
  rw [part,List.take_append,List.take_of_length_le he,List.drop_append_of_le_length (by simp; omega),
    joined_length,joinedWord,List.drop_append_of_le_length (by simpa using hj),set_drop]
  rfl

omit [Fintype V] in
theorem join_frame (ht : VertexTransitive X) (e : V) (J : p.sizes) (x r : List (Letters X p)) :
    frame ht e (joinedWord J x r) = frame ht e (x++r) := by
  rw [joinedWord,frame_append,frame_append,(free_frame ht e).set,(free_frame ht e).set]

theorem join_tax (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (x : List (Letters X p)) :
    (model ht e p w).tax (setTag (some J) x) = (model ht e p w).tax x :=
  (free_tax (mark (p := p) (X := X))).set x (some J)

end LinearCycles.Pieces
end
