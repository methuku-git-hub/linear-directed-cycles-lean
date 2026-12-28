module

public import LinearCycles.Faces

/-! Simple boundaries built by adjoining one face along a single side.
Every new corner contributes +1, while the two old corners can lose at
most two each. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb.Face
variable {m : ℕ}

def boundary (S : Finset (Cell m)) (l : List (Vertex m)) : Prop :=
  (∃ a, route a l a) ∧ (l.map Prod.fst).Nodup ∧
  l.length = 4*S.card + 2 ∧ 6 ≤ totalTurn l ∧
  (∀ x ∈ l, ∃ z ∈ S, ∃ u, x = edge z u) ∧
  ∀ z ∈ S, ∀ u, adj z u ∉ S → edge z u ∈ l

def otherPath (z : Cell m) (u : Side) := (others u).map (edge z)

theorem other_route (z : Cell m) (u : Side) :
    route (dst (edge z u)) (otherPath z u) (edge z u).1 := by
  simp [otherPath,others,route,link,close]

theorem other_length (z : Cell m) (u : Side) : (otherPath z u).length = 5 := rfl
theorem other_line (z : Cell m) (u : Side) : line (otherPath z u) = 4 := by
  have he : ∀ v : Side, (edge z v).2 = v.2 := fun v => rfl
  simp only [otherPath,others,List.map_cons,List.map_nil,line,he,positive]
  decide

theorem replace_turn (z : Cell m) (u : Side) {s : List (Vertex m)} (hs : s ≠ []) :
    totalTurn (edge (adj z u) (opp u)::s) ≤ totalTurn (otherPath z u ++ s) := by
  let x := edge (adj z u) (opp u)
  have hn : otherPath z u ≠ [] := by simp [otherPath,others]
  change totalTurn ([x]++s) ≤ _
  rw [total_append (by simp : [x] ≠ []) hs, total_append hn hs,
    other_line,show line [x] = 0 by rfl]
  linarith [(abs_le.mp (join_bound [x] s)).2,(abs_le.mp (join_bound s [x])).2,
    (abs_le.mp (join_bound (otherPath z u) s)).1,
    (abs_le.mp (join_bound s (otherPath z u))).1]

theorem rotate_route {p s : List (Vertex m)} {a : Node m} {x : Vertex m}
    (h : route a (p++x::s) a) : route (dst x) (s++p) x.1 := by
  obtain ⟨b,hp,hs⟩ := route_append.mp h
  have he : b = x.1 := hs.1
  exact route_append.mpr ⟨a,hs.2,he ▸ hp⟩

variable {S : Finset (Cell m)} {z : Cell m} {u : Side}

theorem one_face (hm : 3 ≤ m) (z : Cell m) : ∃ l, boundary {z} l := by
  let u : Side := (false,0)
  refine ⟨(sides u).map (edge z),⟨(edge z u).1,rfl,other_route z u⟩,?_,?_,?_,?_,?_⟩
  · rw [List.map_map]
    exact (nodup u).map (node_inj hm z)
  · simp [sides,others]
  · change 6 ≤ totalTurn ([edge z u] ++ otherPath z u)
    rw [total_append (by simp) (by simp [otherPath,others]),other_line]
    change (6:ℤ) ≤ 0 + bend 0 2 + 4 + bend 1 0
    decide
  · intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨z,Finset.mem_singleton_self _,v,rfl⟩
  · intro w hw v _
    rw [Finset.mem_singleton.mp hw]
    exact List.mem_map.mpr ⟨v,all _ _,rfl⟩

/-- The four interior vertices on the replacement path are new. -/
theorem fresh (hz : z ∉ S) (ht : ∀ v, adj z v ∈ S → v = u)
    (v : Side) (hv : v ∈ others u) (hne : v ≠ next u)
    (w : Cell m) (hw : w ∈ S) (j : Side) :
    (edge z v).1 ≠ (edge w j).1 := by
  intro he
  rcases meet he with rfl|rfl|rfl
  · contradiction
  · exact (List.nodup_cons.mp (nodup u)).1 ((ht v hw) ▸ hv)
  · exact hne (by rw [← ht _ hw,next_prev])

theorem other_nodup (hm : 3 ≤ m) (hz : z ∉ S) (ht : ∀ v, adj z v ∈ S → v = u)
    {s : List (Vertex m)} (hs : ((edge (adj z u) (opp u)::s).map Prod.fst).Nodup)
    (hc : ∀ x ∈ s, ∃ w ∈ S, ∃ j, x = edge w j) :
    ((otherPath z u ++ s).map Prod.fst).Nodup := by
  rw [List.map_cons,List.nodup_cons] at hs
  rw [List.map_append,List.nodup_append]
  refine ⟨?_,hs.2,?_⟩
  · unfold otherPath
    rw [List.map_map]
    exact (List.nodup_cons.mp (nodup u)).2.map (node_inj hm z)
  · intro a ha b hb he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    by_cases hv' : v = next u
    · subst v
      apply hs.1
      rw [← reverse]
      change dst (edge z u) ∈ s.map Prod.fst
      rw [link,he]
      exact hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨w,hw,j,rfl⟩ := hc y hy
    exact fresh hz ht v hv hv' w hw j he

theorem grow (hm : 3 ≤ m) (hz : z ∉ S) (hu : adj z u ∈ S)
    (ht : ∀ v, adj z v ∈ S → v = u) {l : List (Vertex m)} (hb : boundary S l) :
    ∃ l', boundary (insert z S) l' := by
  obtain ⟨⟨a,ha⟩,hn,hl,hb,hc,hf⟩ := hb
  let x := edge (adj z u) (opp u)
  have hx : x ∈ l := hf _ hu _ (by rwa [back])
  obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp hx
  let s := r++p
  have hs : s ≠ [] := by
    intro he
    have he' : r.length+p.length = 0 := by simpa [s] using congrArg List.length he
    rw [List.length_append,List.length_cons] at hl
    omega
  have mem : ∀ y, y ∈ p++x::r ↔ y = x ∨ y ∈ s := by
    intro y
    simp only [s,List.mem_append,List.mem_cons]
    tauto
  have hs' : ∀ y ∈ s, ∃ w ∈ S, ∃ j, y = edge w j :=
    fun y hy => hc y ((mem _).mpr (Or.inr hy))
  have hno : ((x::s).map Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append_comm,← List.map_append] at hn
    exact hn
  refine ⟨otherPath z u ++ s,?_,other_nodup hm hz ht hno hs',?_,?_,?_,?_⟩
  · have hr : route (dst x) s x.1 := rotate_route ha
    have he : x = cross (edge z u) := (reverse z u).symm
    have h1 : dst x = (edge z u).1 := by rw [he]; exact across_twice _ _
    have h2 : x.1 = dst (edge z u) := congrArg Prod.fst he
    rw [h1,h2] at hr
    exact ⟨_,route_append.mpr ⟨_,other_route z u,hr⟩⟩
  · rw [List.length_append,other_length,Finset.card_insert_of_notMem hz]
    rw [List.length_append,List.length_cons] at hl
    unfold s
    rw [List.length_append]
    omega
  · rw [total_rotate] at hb
    exact hb.trans (replace_turn z u hs)
  · intro y hy
    rcases List.mem_append.mp hy with hv|hv
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
      exact ⟨z,Finset.mem_insert_self _ _,v,rfl⟩
    obtain ⟨w,hw,j,hj⟩ := hs' y hv
    exact ⟨w,Finset.mem_insert_of_mem hw,j,hj⟩
  · intro w hw j hj
    rw [Finset.mem_insert] at hw
    rw [Finset.mem_insert,not_or] at hj
    rcases hw with rfl|hw
    · apply List.mem_append_left
      have hne : j ≠ u := by rintro rfl; exact hj.2 hu
      exact List.mem_map.mpr ⟨_,(List.mem_cons.mp (all u j)).resolve_left hne,rfl⟩
    have hne : edge w j ≠ x := by
      intro he
      obtain ⟨hw',hj'⟩ := edge_inj he
      exact hj.1 (by rw [hw',hj',back])
    exact List.mem_append_right _ (((mem _).mp (hf w hw j hj.2)).resolve_left hne)

end LinearCycles.Honeycomb.Face
