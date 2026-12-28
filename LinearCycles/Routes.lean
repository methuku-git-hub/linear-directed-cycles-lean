module

public import LinearCycles.Projection
public import DirectedCycles.EulerSequence

/-! Lists of oriented edges of the honeycomb. The open turn count omits
both endpoints. The cyclic count includes the join. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb
variable {m : ℕ}

def dst (x : Vertex m) := across x.1 x.2

def route (a : Node m) : List (Vertex m) → Node m → Prop
  | [], b => a = b
  | x::l, b => a = x.1 ∧ route (dst x) l b

def line : List (Vertex m) → ℤ
  | [] => 0
  | [_] => 0
  | x::y::l => bend x.2 y.2 + line (y::l)

def join (l r : List (Vertex m)) : ℤ :=
  match l.getLast?, r.head? with
  | some x, some y => bend x.2 y.2
  | _, _ => 0

def totalTurn (l : List (Vertex m)) := line l + join l l

theorem bend_bound : ∀ i j, |bend i j| ≤ 1 := by decide

theorem join_bound (l r : List (Vertex m)) : |join l r| ≤ 1 := by
  unfold join
  split
  · exact bend_bound _ _
  · decide

theorem line_bound (l : List (Vertex m)) : |line l| ≤ (l.length:ℤ) - 1 ∨ l = [] := by
  induction l with
  | nil => exact Or.inr rfl
  | cons x l ih =>
    left
    cases l with
    | nil => simp [line]
    | cons y l =>
      have h := ih.resolve_right (by simp)
      rw [line,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [abs_add_le (bend x.2 y.2) (line (y::l)),bend_bound x.2 y.2]

theorem line_append (l r : List (Vertex m)) :
    line (l++r) = line l + join l r + line r := by
  induction l with
  | nil => simp [line,join]
  | cons x l ih =>
    cases l with
    | nil => cases r <;> simp [line,join]
    | cons y l =>
      have he : join (x::y::l) r = join (y::l) r := by simp [join]
      rw [List.cons_append,List.cons_append,line,← List.cons_append,ih,line,he]
      ring

theorem total_append {l r : List (Vertex m)} (hl : l ≠ []) (hr : r ≠ []) :
    totalTurn (l++r) = line l + join l r + line r + join r l := by
  unfold totalTurn
  rw [line_append]
  simp only [join,List.getLast?_append_of_ne_nil _ hr,List.head?_append_of_ne_nil _ hl]

theorem total_rotate (l r : List (Vertex m)) : totalTurn (l++r) = totalTurn (r++l) := by
  by_cases hl : l = []
  · simp [hl]
  by_cases hr : r = []
  · simp [hr]
  rw [total_append hl hr,total_append hr hl]
  ring

theorem route_append {a b : Node m} {l r : List (Vertex m)} :
    route a (l++r) b ↔ ∃ c, route a l c ∧ route c r b := by
  induction l generalizing a with
  | nil => simp [route]
  | cons x l ih => simp [route,ih,and_assoc]

namespace route
variable {a b : Node m} {l : List (Vertex m)}
theorem head (h : route a l b) (x) (hx : x ∈ l.head?) : a = x.1 := by
  cases l with
  | nil => simp at hx
  | cons y l => simpa [show x=y by simpa [eq_comm] using hx] using h.1

theorem last (h : route a l b) (x) (hx : x ∈ l.getLast?) : dst x = b := by
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨c,_,hc⟩ := route_append.mp h
  exact hc.2

theorem chain (h : route a l b) : l.IsChain (fun x y => y.1 = dst x) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.isChain_cons]
    exact ⟨fun y hy => (head h.2 y hy).symm,ih h.2⟩

theorem circular (h : route a l a) : CircularChain (fun x y => y.1 = dst x) l :=
  ⟨h.chain,fun x hx y hy => (h.head y hy).symm.trans (h.last x hx).symm⟩
end route

theorem repeat_split {l : List (Vertex m)} (h : ¬ (l.map Prod.fst).Nodup) :
    ∃ (p q r : List (Vertex m)) (x y : Vertex m), l = p ++ x::(q ++ y::r) ∧ x.1 = y.1 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x.1 ∈ l.map Prod.fst
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
      obtain ⟨q,r,hr⟩ := List.mem_iff_append.mp hy
      exact ⟨[],q,r,x,y,by simp [hr],he.symm⟩
    · obtain ⟨p,q,r,y,z,he,hy⟩ := ih (by simpa [hx] using h)
      exact ⟨x::p,q,r,y,z,by simp [he],hy⟩

end LinearCycles.Honeycomb
