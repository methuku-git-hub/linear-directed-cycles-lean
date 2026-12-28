module

public import LinearCycles.Return

/-! Turns along a route whose departure nodes are all distinct. Its
arrival node need not be new. -/

public section
namespace LinearCycles.Honeycomb
variable {m : ℕ} {a b : Node m} {l : List (Vertex m)}

theorem falls_chain (f : Node m → ℕ)
    (hc : l.IsChain (fun x y => y.1 = dst x))
    (hi : l.IsChain (fun x y => f x.1 < f y.1)) : falls f l ≤ 1 := by
  induction l with
  | nil => simp [falls]
  | cons x l ih =>
    rw [falls_cons]
    cases l with
    | nil => simp [falls]; split <;> omega
    | cons y t =>
      rw [List.isChain_cons_cons] at hc hi
      have h := hi.1
      rw [hc.1] at h
      rw [ite_eq_left h,zero_add]
      exact ih hc.2 hi.2

theorem falls_simple (hc : route a l b) (hi : (l.map Prod.fst).Nodup) :
    ∃ f, falls f l ≤ 1 := by
  classical
  let f := fun x => (l.map Prod.fst).idxOf x
  refine ⟨f,falls_chain f hc.chain ?_⟩
  apply List.isChain_iff_getElem.mpr
  intro i hi'
  have ha := hi.idxOf_getElem i (by simp;omega)
  have hb := hi.idxOf_getElem (i+1) (by simp;omega)
  simp only [List.getElem_map] at ha hb
  unfold f
  rw [ha,hb]
  omega

theorem open_route [NeZero m] (hc : route a l b) (hi : (l.map Prod.fst).Nodup) :
    line l ≤ 22*(m:ℤ)+18 := by
  obtain ⟨f,hf⟩ := falls_simple hc hi
  obtain ⟨r,hr,hq⟩ := short_return b a
  by_cases hl : l = []
  · simp [hl,line]; omega
  have ht := closed_route f (route_append.mpr ⟨b,hc,hr⟩) (by simp [hl])
  rw [falls_append, totalTurn,line_append] at ht
  have hj := (abs_le.mp (join_bound l r)).1
  have hk := (abs_le.mp (join_bound (l++r) (l++r))).1
  have hd := falls_le f r
  rcases line_bound r with h | rfl
  · have hy := (abs_le.mp h).1
    omega
  rw [show line ([] : List (Vertex m)) = 0 by rfl] at ht
  simp only [List.length_nil] at hd
  omega

end LinearCycles.Honeycomb
