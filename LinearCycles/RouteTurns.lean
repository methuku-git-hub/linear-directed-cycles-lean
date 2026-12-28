module

public import LinearCycles.Routes

/-! Turning along a closed walk, charged to edges going backwards or
staying level in an arbitrary integer height function. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb
variable {m : ℕ} {a b : Node m} {l : List (Vertex m)}

theorem line_range (E : ℕ → Vertex m) (n : ℕ) :
    line ((List.range (n+1)).map E) = turns E n := by
  induction n with
  | zero => simp [line,turns]
  | succ n ih =>
    have he : ((List.range (n+1)).map E).getLast? = some (E n) := by
      rw [List.range_succ,List.map_append]
      simp
    rw [List.range_succ,List.map_append,line_append,ih]
    unfold turns join
    rw [Finset.sum_range_succ,he]
    simp [line]

theorem polygon_of_route (ha : route a l a) (h : 3 ≤ l.length)
    (hi : (l.map Prod.fst).Nodup) :
    ∃ E : ℕ → Vertex m, Polygon E l.length ∧ totalTurn l = turns E l.length := by
  let F := fun i => (⟨i%l.length,Nat.mod_lt _ (by omega)⟩ : Fin l.length)
  let E := fun i => l.get (F i)
  have hp : ∀ i, E (i+l.length) = E i := by
    intro i
    have he : F (i+l.length) = F i := by ext; simp [F]
    exact congrArg l.get he
  have hx : ∀ i (h : i < l.length), E i = l[i] := by
    intro i hi'
    simp [E,F,Nat.mod_eq_of_lt hi']
  have hmap : (List.range l.length).map E = l := by
    apply List.ext_getElem (by simp)
    intro i _ hi'
    simp only [List.getElem_map,List.getElem_range]
    exact hx _ hi'
  have hP : Polygon E l.length := by
    refine ⟨h,hp,?_,simple_periodic (fun i => (E i).1) (fun i => by rw [hp]) ?_⟩
    · intro i
      have he : F (i+1) = finRotate l.length (F i) := by
        let _ : NeZero l.length := ⟨by omega⟩
        rw [finRotate_apply]
        ext
        simp only [F,Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_add_mod]
      unfold E
      rw [he]
      exact circularChain_get l (by omega) ha.circular (F i)
    · intro i j hij hj
      have h' := List.pairwise_iff_getElem.mp hi i j (by simp; omega) (by simp; omega) hij
      rw [hx i (by omega),hx j hj]
      simpa only [List.getElem_map] using h'
  have hh : l.head? = some (E 0) := by
    rw [hx 0 (by omega), List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
  have hen : E l.length = E 0 := by simpa using hp 0
  have ht := line_range E l.length
  rw [List.range_succ,List.map_append,hmap,List.map_cons,line_append,hen] at ht
  have heq : totalTurn l = turns E l.length := by
    rw [← ht,totalTurn]
    simp [join,hh,line]
  exact ⟨E,hP,heq⟩

theorem simple_route (ha : route a l a) (hl : l ≠ []) (hi : (l.map Prod.fst).Nodup) :
    |totalTurn l| ≤ 6 := by
  by_cases h : 3 ≤ l.length
  · obtain ⟨E,hP,heq⟩ := polygon_of_route ha h hi
    rw [heq]
    exact hP.turn_bound.1
  have ht := (line_bound l).resolve_right hl
  exact (abs_add_le _ _).trans (by linarith [join_bound l l])

def falls (f : Node m → ℕ) (l : List (Vertex m)) : ℕ :=
  (l.map fun x => if f x.1 < f (dst x) then (0:ℕ) else 1).sum

theorem falls_append (f : Node m → ℕ) (l r : List (Vertex m)) :
    falls f (l++r) = falls f l + falls f r := by simp [falls]

theorem falls_cons (f : Node m → ℕ) (x : Vertex m) (l : List (Vertex m)) :
    falls f (x::l) = (if f x.1 < f (dst x) then 0 else 1) + falls f l := by simp [falls]

theorem falls_le (f : Node m → ℕ) (l : List (Vertex m)) : falls f l ≤ l.length := by
  induction l with
  | nil => simp [falls]
  | cons x l ih =>
    rw [falls_cons,List.length_cons]
    split <;> omega

theorem falls_pos (f : Node m → ℕ) (ha : route a l a) (hl : l ≠ []) : 1 ≤ falls f l := by
  have up : ∀ (r : List (Vertex m)) (b : Node m), route b r a → falls f r = 0 →
      f b ≤ f a ∧ (r ≠ [] → f b < f a) := by
    intro r
    induction r with
    | nil =>
      intro b hb _
      change b = a at hb
      simp [hb]
    | cons x r ih =>
      intro b hb hf
      rw [falls_cons] at hf
      rw [hb.1]
      have h' := (ih (dst x) hb.2 (by omega)).1
      split at hf <;> constructor <;> intros <;> omega
  by_contra! he
  exact (lt_irrefl _) ((up l a ha (by omega)).2 hl)

theorem split_turn {u v : List (Vertex m)} (hu : u ≠ []) (hv : v ≠ []) :
    totalTurn (u++v) ≤ totalTurn u + totalTurn v + 4 := by
  rw [total_append hu hv, totalTurn,totalTurn]
  linarith [(abs_le.mp (join_bound u v)).2, (abs_le.mp (join_bound v u)).2,
    (abs_le.mp (join_bound u u)).1,(abs_le.mp (join_bound v v)).1]

theorem closed_route (f : Node m → ℕ) (ha : route a l a) (hl : l ≠ []) :
    totalTurn l ≤ 10*(falls f l:ℤ) - 4 := by
  induction l using (measure (fun t : List (Vertex m) => t.length)).wf.induction generalizing a with
  | h l ih =>
    by_cases hi : (l.map Prod.fst).Nodup
    · have hb := (abs_le.mp (simple_route ha hl hi)).2
      have := falls_pos f ha hl
      omega
    obtain ⟨p,q,r,x,y,rfl,he⟩ := repeat_split hi
    obtain ⟨b,hp,hb⟩ := route_append.mp ha
    have he' : b = x.1 := hb.1
    have hu := hb.2
    change route (dst x) (q ++ y::r) a at hu
    obtain ⟨c,hq,hc⟩ := route_append.mp hu
    have hxy : c = b := hc.1.trans (he.symm.trans he'.symm)
    subst c
    have h₁ : route b (x::q) b := ⟨he',hq⟩
    have h₂ : route b (y::r++p) b := route_append.mpr ⟨a,hc,hp⟩
    have h₃ : y::r++p ≠ [] := by simp
    have ia := ih (x::q) (by
      change (x::q).length < (p++x::(q++y::r)).length
      simp only [List.length_append,List.length_cons]
      omega) h₁ (by simp)
    have ib := ih (y::r++p) (by
      change (y::r++p).length < (p++x::(q++y::r)).length
      simp only [List.length_append,List.length_cons]
      omega) h₂ h₃
    rw [total_rotate, show x::(q++y::r)++p = (x::q)++(y::r++p) by simp]
    apply le_trans (split_turn (by simp) h₃)
    have hf : falls f (p ++ x::(q++y::r)) = falls f (x::q) + falls f (y::r++p) := by
      simp only [falls_append,falls_cons]
      omega
    rw [hf,Nat.cast_add]
    linarith

end LinearCycles.Honeycomb
