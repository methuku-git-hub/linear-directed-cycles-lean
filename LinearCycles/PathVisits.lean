module

public import LinearCycles.OpenRoute
public import LinearCycles.CycleStream

/-! Extracting the internal visits of a directed path. The first and
last visits are allowed to use a single vertex. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb
variable {m : ℕ} {x y : Vertex m} {p r : List (Vertex m)}

def visit (x y : Vertex m) (p : List (Vertex m)) :=
  (p = [x] ∧ y = x) ∨ (p = [x,turn x] ∧ y = turn x) ∨
    (p = [x,turn x,turn (turn x)] ∧ y = turn (turn x))

theorem peel (hn : (x::r).Nodup) (hc : (x::r).IsChain (graph m))
    (hl : 4 ≤ (x::r).length) :
    ∃ p y t, x::r = p ++ cross y :: t ∧ visit x y p := by
  obtain _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ := r <;> simp only [List.length_cons,List.length_nil] at hl
  all_goals try omega
  simp only [List.isChain_cons_cons] at hc
  obtain ⟨ha,hb,hc,_⟩ := hc
  rcases ha with rfl|rfl
  · rcases hb with rfl|rfl
    · rcases hc with rfl|rfl
      · simp [turn_three] at hn
      · exact ⟨_,_,t,rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨_,_,_::t,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨_,_,_::_::t,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem visit_data (hv : visit x y p) : y ∈ p ∧ 1 ≤ p.length ∧ p.length ≤ 3 := by
  rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem visit_inner (hv : visit x y p) (hn : cross x ∉ p ++ cross y :: r) :
    x ∈ p ∧ turn x ∈ p ∧ x.1 = y.1 ∧ 2*(p.length:ℤ) = 5 + bend x.2 y.2 := by
  rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp at hn
  · have hh : ∀ i : Fin 3, (4:ℤ) = 5 + bend i (i+1) := by decide
    exact ⟨by simp,by simp,rfl,hh _⟩
  · have hh : ∀ i : Fin 3, (6:ℤ) = 5 + bend i (i+1+1) := by decide
    exact ⟨by simp,by simp,rfl,hh _⟩

theorem line_cross (x : Vertex m) (l : List (Vertex m)) :
    line (cross x::l) = line (x::l) := by cases l <;> rfl

theorem record_visits (a : Vertex m) (l : List (Vertex m))
    (hn : (a::l).Nodup) (hc : (a::l).IsChain (graph m)) (hx : cross a ∉ a::l) :
    ∃ (s : List (Vertex m)) (b : Node m), route a.1 s b ∧ (s.map Prod.fst).Nodup ∧
      (∀ v ∈ s, ∃ z ∈ a::l, turn z ∈ a::l ∧ z.1 = v.1) ∧
      2*((a::l).length:ℤ) ≤ 6+5*s.length + line (a::s) := by
  by_cases hl : 4 ≤ (a::l).length
  · obtain ⟨p,y,t,he,hv⟩ := peel hn hc hl
    rw [he] at hn hc hx ⊢
    obtain ⟨h1,h2,h3,h4⟩ := visit_inner hv hx
    obtain ⟨hy,hp,_⟩ := visit_data hv
    obtain ⟨_,hr,hdis⟩ := List.nodup_append.mp hn
    have hd : p.Disjoint (cross y :: t) := List.disjoint_left.mpr
      (fun z hz hw => hdis z hz z hw rfl)
    have hne : cross (cross y) ∉ cross y::t := by
      rw [cross_twice]
      exact List.disjoint_left.mp hd hy
    obtain ⟨s,b,hr',hs,hw,hb⟩ := record_visits (cross y) t hr hc.right_of_append hne
    refine ⟨y::s,b,⟨h3,hr'⟩,?_,?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,hs⟩
      intro h
      obtain ⟨v,hv',he'⟩ := List.mem_map.mp h
      obtain ⟨z,hz,ht,hz'⟩ := hw v hv'
      have h₁ := List.disjoint_left.mp hd h1
      have h₂ := List.disjoint_left.mp hd h2
      rcases no_revisit (a := a) (b := z) (h3.trans (hz'.trans he').symm) with e|e|e
      · exact h₁ (e.symm ▸ hz)
      · exact h₁ (e.symm ▸ ht)
      · exact h₂ (e.symm ▸ hz)
    · intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨a,List.mem_append_left _ h1,List.mem_append_left _ h2,h3⟩
      obtain ⟨z,hz,ht,hz'⟩ := hw v h
      exact ⟨z,List.mem_append_right _ hz,List.mem_append_right _ ht,hz'⟩
    · rw [line_cross] at hb
      rw [List.length_append,Nat.cast_add,List.length_cons (a := y),Nat.cast_add,
        Nat.cast_one,line]
      linarith
  · rw [List.length_cons] at hl
    exact ⟨[],a.1,rfl,by simp,by simp,by simp [line]; omega⟩
termination_by l.length
decreasing_by
  have := congrArg List.length he
  simp only [List.length_cons,List.length_append] at this
  omega

theorem path_vertices [NeZero m] (hm : 2 ≤ m) {u v : Vertex m}
    (P : SimplePath (graph m) u v) : P.vertices.length ≤ 5*m^2 + 20*m := by
  by_cases hl : 4 ≤ P.vertices.length
  · obtain ⟨l,he⟩ := List.head?_eq_some_iff.mp P.head
    have hn := P.nodup
    have hc := P.chain
    rw [he] at hn hc hl ⊢
    obtain ⟨p,y,t,he',hv⟩ := peel hn hc hl
    rw [he'] at hn hc ⊢
    obtain ⟨hy,_,hp⟩ := visit_data hv
    obtain ⟨_,hr,hdis⟩ := List.nodup_append.mp hn
    have hd : p.Disjoint (cross y :: t) := List.disjoint_left.mpr
      (fun z hz hw => hdis z hz z hw rfl)
    have hne : cross (cross y) ∉ cross y::t := by
      rw [cross_twice]
      exact List.disjoint_left.mp hd hy
    obtain ⟨s,b,hr',hs,_,hb⟩ := record_visits (cross y) t hr hc.right_of_append hne
    have hlen : s.length ≤ 2*m^2 := by
      simpa [Node,Cell,ZMod.card,sq] using List.Nodup.length_le_card hs
    have ht := open_route hr' hs
    have hline : line (cross y::s) ≤ 1 + line s := by
      cases s with
      | nil => simp [line]
      | cons z r =>
        rw [line]
        linarith [(abs_le.mp (bend_bound (cross y).2 z.2)).2]
    rw [List.length_append]
    omega
  omega

end LinearCycles.Honeycomb
