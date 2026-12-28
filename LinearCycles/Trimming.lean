module

public import DirectedCycles.Paths

/-!
Cyclic trimming. The arc relation may depend on the walk, so a retained
piece can only use arcs actually present in that walk. We minimize with
the junction vertices variable. This avoids any assumption on the order
in which intersections occur.
-/

@[expose] public section
open DirectedCycles
namespace LinearCycles

variable {V : Type*} {m : ℕ}

structure Piece (R : Digraph V) (S : Set V) (x y : V) (l : List V) : Prop where
  nodup : l.Nodup
  head : l.head? = some x
  last : l.getLast? = some y
  chain : l.IsChain R
  inside : ∀ z ∈ l, z ∈ S

namespace Piece
variable {R : Digraph V} {S : Set V} {x y v : V} {l : List V}

def path (p : Piece R S x y l) : SimplePath R x y :=
  ⟨l, p.nodup, p.head, p.last, p.chain⟩

theorem start (p : Piece R S x y l) : x ∈ S := by
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp p.head
  exact p.inside x (by simp [ht])

theorem finish (p : Piece R S x y l) : y ∈ S := by
  obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp p.last
  exact p.inside y (by simp [ht])

theorem shortenLeft (p : Piece R S x y l) (hv : v ∈ l.dropLast) :
    ∃ l', Piece R S x v l' ∧ l'.length < l.length := by
  obtain ⟨a,b,hab⟩ := List.mem_iff_append.mp hv
  have he : l = (a ++ [v]) ++ (b ++ [y]) := by
    have ht : l = l.dropLast ++ [y] := p.path.eq_dropLast_append
    rw [ht,hab]
    simp
  have hn := p.nodup
  have hc := p.chain
  have hh := p.head
  rw [he] at hn hc hh
  refine ⟨a ++ [v], ⟨(List.nodup_append.mp hn).1, ?_, by simp, hc.left_of_append, ?_⟩, ?_⟩
  · cases a <;> simpa using hh
  · intro z hz
    exact p.inside z (he.symm ▸ List.mem_append_left _ hz)
  · simp [he]

theorem shortenRight (p : Piece R S x y l) (hv : v ∈ l) :
    ∃ l', Piece R S v y l' ∧ l'.length ≤ l.length := by
  obtain ⟨a,b,hab⟩ := List.mem_iff_append.mp hv
  have hn := p.nodup
  have hc := p.chain
  have hh := p.last
  rw [hab] at hn hc hh
  refine ⟨v::b, ⟨(List.nodup_append.mp hn).2.1, rfl, ?_, hc.right_of_append, ?_⟩, ?_⟩
  · simpa using hh
  · intro z hz
    exact p.inside z (hab.symm ▸ List.mem_append_right _ hz)
  · simp [hab]

end Piece

private theorem noShortPeriod (hm : 4 ≤ m) (i : Fin m) :
    let f := finRotate m
    f i ≠ i ∧ f (f i) ≠ i ∧ f (f (f i)) ≠ i := by
  let _ : NeZero m := ⟨by omega⟩
  let f := finRotate m
  have step : ∀ j : Fin m, (f j).val = j.val+1 ∨ (f j).val + m = j.val+1 := by
    intro j
    simp only [f, finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
    by_cases hj : j.val + 1 < m
    · exact Or.inl (Nat.mod_eq_of_lt hj)
    · right
      rw [show j.val + 1 = m by omega, Nat.mod_self, zero_add]
  have h := step i
  have h' := step (f i)
  have h'' := step (f (f i))
  change f i ≠ i ∧ f (f i) ≠ i ∧ f (f (f i)) ≠ i
  omega

/-- The support intersection condition includes vertices at the two ends. -/
def Separated (S : Fin m → Set V) : Prop :=
  ∀ i j, ∀ v ∈ S i, v ∈ S j → i = j ∨ finRotate m i = j ∨ finRotate m j = i

theorem trim (hm : 4 ≤ m) (D : Digraph V) (R : Fin m → Digraph V)
    (S : Fin m → Set V) (hD : ∀ i u v, R i u v → D u v)
    (sep : Separated S)
    (init : ∃ (x : Fin m → V) (l : Fin m → List V),
      ∀ i, Piece (R i) (S i) (x i) (x (finRotate m i)) (l i)) :
    ∃ (C : Cycle D) (x : Fin m → V) (l : Fin m → List V),
      (∀ i, Piece (R i) (S i) (x i) (x (finRotate m i)) (l i)) ∧
      (∀ i, x i ≠ x (finRotate m i)) ∧
      C.length = ∑ i, (l i).dropLast.length ∧ m ≤ C.length ∧
      List.ofFn C.vertex = (List.ofFn (fun i => (l i).dropLast)).flatten := by
  classical
  let f := finRotate m
  let good := fun (x : Fin m → V) (l : Fin m → List V) =>
    ∀ i, Piece (R i) (S i) (x i) (x (f i)) (l i)
  let pred := fun n : ℕ => ∃ x l, good x l ∧ ∑ i, (l i).length = n
  have existsN : ∃ n, pred n := by
    obtain ⟨x,l,h⟩ := init
    exact ⟨_,x,l,h,rfl⟩
  obtain ⟨x,l,h,hlen⟩ := Nat.find_spec existsN
  have hne : ∀ i, x i ≠ x (f i) := by
    intro i he
    obtain ⟨j,rfl⟩ := f.surjective i
    have hj := (h j).finish
    rw [he] at hj
    obtain ⟨a,b,c⟩ := noShortPeriod hm j
    rcases sep j (f (f j)) _ hj (h _).start with e | e | e
    · exact b e.symm
    · exact a (f.injective e.symm)
    · exact c e
  have adjacent : ∀ i, ∀ v ∈ (l i).dropLast, v ∉ l (f i) := by
    intro i v hv hw
    have hfi : f i ≠ i := (noShortPeriod hm i).1
    obtain ⟨p,hp,hs⟩ := (h i).shortenLeft hv
    obtain ⟨q,hq,ht⟩ := (h (f i)).shortenRight hw
    let y := fun k => if k = f i then v else x k
    let u := fun k => if k = i then p else if k = f i then q else l k
    have hu : good y u := by
      intro k
      by_cases hk : k = i
      · subst k
        simpa [y, u, hfi.symm] using hp
      by_cases hk' : k = f i
      · subst k
        have hff : f (f i) ≠ f i := f.injective.ne hfi
        simpa [y, u, hfi, hff] using hq
      have hki : f k ≠ f i := f.injective.ne hk
      simpa [y, u, hk, hk', hki] using h k
    have hlt : ∑ k, (u k).length < ∑ k, (l k).length := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hki : k = i
        · subst k
          simpa [u] using hs.le
        by_cases hk : k = f i
        · subst k
          simpa [u,hfi] using ht
        simp [u,hki,hk]
      · exact ⟨i, Finset.mem_univ _, by simpa [u] using hs⟩
    rw [hlen] at hlt
    exact (Nat.find_min existsN hlt) ⟨y,u,hu,rfl⟩
  have disj : ∀ i j, i ≠ j → (l i).dropLast.Disjoint (l j).dropLast := by
    intro i j hij
    apply List.disjoint_left.mpr
    intro v hv hw
    have vi := List.dropLast_sublist _ |>.subset hv
    have vj := List.dropLast_sublist _ |>.subset hw
    rcases sep i j v ((h i).inside v vi) ((h j).inside v vj) with e | e | e
    · exact hij e
    · exact adjacent i v hv (e.symm ▸ vj)
    · exact adjacent j v hw (e.symm ▸ vi)
  obtain ⟨C,hC,hsize,hlist⟩ := cycle_of_disjoint_segments (D := D) (by omega : 2 ≤ m)
    (fun i => (l i).dropLast)
    (fun i => (h i).path.dropLast_nonempty (hne i))
    (fun i => (h i).nodup.sublist (List.dropLast_sublist _)) disj
    (fun i => (h i).chain.dropLast.imp (hD i))
    (by
      intro i z hz w hw
      have hw' : w = x (f i) := by
        have hh : (l (f i)).dropLast.head? = some (x (f i)) :=
          (h (f i)).path.dropLast_head (hne (f i))
        change w ∈ (l (f i)).dropLast.head? at hw
        simpa only [hh, Option.mem_some_iff, eq_comm] using hw
      subst w
      exact hD i _ _ ((h i).path.dropLast_last_arc z hz))
  exact ⟨C,x,l,h,hne,hC,hsize,hlist⟩

end LinearCycles
