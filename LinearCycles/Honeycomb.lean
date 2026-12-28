module

public import LinearCycles.TwoGenerators
public import Mathlib.Data.ZMod.Basic

/-! The directed triangles on the m by m honeycomb quotient. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb
abbrev Cell (m : ℕ) := ZMod m × ZMod m
abbrev Node (m : ℕ) := Bool × Cell m
abbrev Vertex (m : ℕ) := Node m × Fin 3
variable {m : ℕ}

def d (m : ℕ) (i : Fin 3) : Cell m :=
  if i = 0 then 0 else if i = 1 then (1,0) else (0,1)

def across (u : Node m) (i : Fin 3) : Node m :=
  (!u.1, if u.1 then u.2 - d m i else u.2 + d m i)

def turn (x : Vertex m) : Vertex m := (x.1,x.2+1)

def cross (x : Vertex m) : Vertex m := (across x.1 x.2,x.2)

def graph (m : ℕ) : Digraph (Vertex m) := fun x y => y = turn x ∨ y = cross x

def A (z : Cell m) (i : Fin 3) : Vertex m := ((false,z),i)
def B (z : Cell m) (i : Fin 3) : Vertex m := ((true,z),i)

theorem size [NeZero m] : Fintype.card (Vertex m) = 6*m^2 := by
  simp [Vertex,Node,Cell,ZMod.card]
  ring

theorem across_twice (u : Node m) (i : Fin 3) : across (across u i) i = u := by
  rcases u with ⟨_|_,z⟩ <;> simp [across]

theorem cross_twice (x : Vertex m) : cross (cross x) = x := by
  simp [cross,across_twice]

theorem cross_back (x : Vertex m) : graph m (cross x) x :=
  Or.inr (cross_twice x).symm

theorem turn_no_back (x : Vertex m) : ¬ graph m (turn x) x := by
  rcases x with ⟨⟨b,z⟩,i⟩
  intro h
  rcases h with h|h
  · have he : i = i+1+1 := congrArg Prod.snd h
    fin_cases i <;> contradiction
  · have he : i = i+1 := congrArg Prod.snd h
    fin_cases i <;> contradiction

theorem loopless : Loopless (graph m) := by
  rintro ⟨⟨b,z⟩,i⟩ (h|h)
  · have he : i = i+1 := congrArg Prod.snd h
    fin_cases i <;> contradiction
  · have he : b = !b := congrArg (fun x : Vertex m => x.1.1) h
    cases b <;> contradiction

theorem triangle (u : Node m) (i j : Fin 3) : Reachable (graph m) (u,i) (u,j) := by
  have h : j = i ∨ j = i+1 ∨ j = i+1+1 := by fin_cases i <;> fin_cases j <;> decide
  rcases h with rfl|rfl|rfl
  · exact .refl
  · exact .single (Or.inl rfl)
  · exact .tail (.single (Or.inl rfl) : Reachable (graph m) (u,i) (u,i+1)) (Or.inl rfl)

theorem advance (z : Cell m) (i : Fin 3) : Reachable (graph m) (A z 0) (A (z+d m i) 0) := by
  have h := triangle (false,z) 0 i
  have hb : Reachable (graph m) (A z 0) (B (z+d m i) i) := h.tail (Or.inr rfl)
  have hc := hb.trans (triangle _ i 0)
  apply hc.tail
  right
  simp [cross,A,d,across]

theorem from_zero [NeZero m] (x : Vertex m) : Reachable (graph m) (A 0 0) x := by
  have row : ∀ a : ℕ, Reachable (graph m) (A 0 0) (A (a,0) 0) := by
    intro a
    induction a with
    | zero => simp; exact .refl
    | succ a ih =>
      apply ih.trans
      simpa [Reachable,d,Prod.mk_add_mk] using advance ((a:ZMod m),0) 1
  have col : ∀ (a b : ℕ), Reachable (graph m) (A 0 0) (A (a,b) 0) := by
    intro a b
    induction b with
    | zero => simpa using row a
    | succ b ih =>
      apply ih.trans
      simpa [Reachable,d,Prod.mk_add_mk] using advance ((a:ZMod m),(b:ZMod m)) 2
  rcases x with ⟨⟨b,x,y⟩,i⟩
  have he : Reachable (graph m) (A 0 0) (A (x,y) 0) := by simpa using col x.val y.val
  cases b
  · exact he.trans (triangle _ _ _)
  · have hh : Reachable (graph m) (A 0 0) (B (x,y) 0) :=
      he.tail (Or.inr (by simp [B,cross,A,across,d]))
    exact hh.trans (triangle _ _ _)

theorem connected [NeZero m] : Connected (graph m) := by
  intro x y
  have h : ∀ a, Relation.ReflTransGen (fun u v => graph m u v ∨ graph m v u) (A 0 0) a := by
    intro a
    exact reachable_map id (D := graph m) (E := fun u v => graph m u v ∨ graph m v u)
      (fun _ _ h => Or.inl h) (from_zero a)
  have hb := h x
  have hr : Relation.ReflTransGen (fun u v => graph m u v ∨ graph m v u) x (A 0 0) := by
    induction hb with
    | refl => exact .refl
    | tail _ hu ih => exact .head hu.symm ih
  exact hr.trans (h y)

end LinearCycles.Honeycomb
