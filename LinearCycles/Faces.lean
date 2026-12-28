module

public import LinearCycles.RouteTurns

/-! Oriented hexagons. A side is indexed by the type of its tail and its
outgoing label. Labels decrease by one around the chosen orientation. -/

@[expose] public section
namespace LinearCycles.Honeycomb.Face

abbrev Side := Bool × Fin 3
def next (u : Side) : Side := (!u.1,u.2+2)
def prev (u : Side) : Side := (!u.1,u.2+1)
def opp (u : Side) : Side := (!u.1,u.2)
theorem opposite : ∀ u, opp (opp u) = u := by decide
theorem prev_next : ∀ u, prev (next u) = u := by decide
theorem next_prev : ∀ u, next (prev u) = u := by decide

def others (u : Side) := [next u,next (next u),next (next (next u)),
  next (next (next (next u))),next (next (next (next (next u))))]
def sides (u : Side) := u :: others u

theorem all : ∀ u v, v ∈ sides u := by decide
theorem nodup : ∀ u, (sides u).Nodup := by decide
theorem close : ∀ u, next (next (next (next (next (next u))))) = u := by decide
theorem positive : ∀ u, bend u.2 (next u).2 = 1 := by decide

variable {m : ℕ}
def origin (m : ℕ) (u : Side) : Cell m :=
  if u.1 then
    if u.2 = 0 then (0,0) else if u.2 = 1 then (0,1) else (-1,1)
  else
    if u.2 = 0 then (-1,1) else if u.2 = 1 then (-1,0) else (0,0)

def diff (m : ℕ) (u : Side) : Cell m :=
  if u.1 then
    if u.2 = 0 then (1,-1) else if u.2 = 1 then (0,1) else (-1,0)
  else
    if u.2 = 0 then (-1,1) else if u.2 = 1 then (0,-1) else (1,0)

def edge (z : Cell m) (u : Side) : Vertex m := ((u.1,z + origin m u),u.2)
def adj (z : Cell m) (u : Side) := z + diff m u

theorem link (z : Cell m) (u : Side) : dst (edge z u) = (edge z (next u)).1 := by
  rcases u with ⟨b,i⟩
  cases b <;> fin_cases i <;> ext <;> simp [dst,edge,across,d,next,origin]
  abel

theorem reverse (z : Cell m) (u : Side) :
    cross (edge z u) = edge (adj z u) (opp u) := by
  rcases u with ⟨b,i⟩
  cases b <;> fin_cases i <;> ext <;> simp [edge,cross,across,d,opp,adj,origin,diff]
  abel

theorem back (z : Cell m) (u : Side) : adj (adj z u) (opp u) = z := by
  rcases u with ⟨b,i⟩
  cases b <;> fin_cases i <;> ext <;> simp [adj,opp,diff]

theorem edge_inj {z w : Cell m} {u v : Side} (h : edge z u = edge w v) :
    z = w ∧ u = v := by
  have he : u = v := Prod.ext (congrArg (fun x : Vertex m => x.1.1) h) (congrArg (fun x : Vertex m => x.2) h)
  subst v
  exact ⟨add_right_cancel (congrArg (fun x : Vertex m => x.1.2) h : z + origin m u = w + _),rfl⟩

theorem meet {z w : Cell m} {u v : Side} (h : (edge z u).1 = (edge w v).1) :
    w = z ∨ w = adj z u ∨ w = adj z (prev u) := by
  have hb : u.1 = v.1 := congrArg (fun x : Node m => x.1) h
  have he : z + origin m u = w + origin m v := congrArg Prod.snd h
  have h' : w = z + (origin m u - origin m v) := by
    rw [← add_sub_assoc,he,add_sub_cancel_right]
  rw [h']
  rcases u with ⟨b,i⟩
  rcases v with ⟨c,j⟩
  change b = c at hb
  subst c
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [adj,origin,diff,prev,Prod.ext_iff]

theorem residues (hm : 3 ≤ m) :
    (1:ZMod m) ≠ 0 ∧ (-1:ZMod m) ≠ 0 ∧ (1:ZMod m) ≠ -1 := by
  have hn : (1:ZMod m) ≠ 0 := by
    let _ : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero
  refine ⟨hn,neg_ne_zero.mpr hn,?_⟩
  intro he
  have ht : ((2:ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_ofNat,← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp he
  have := congrArg ZMod.val ht
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : 2 < m),ZMod.val_zero] at this
  omega

theorem node_inj (hm : 3 ≤ m) (z : Cell m) :
    Function.Injective (fun u => (edge z u).1) := by
  obtain ⟨a,b,c⟩ := residues hm
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  have huv : u = v := congrArg Prod.fst he
  subst v
  cases u <;> fin_cases i <;> fin_cases j <;>
    simp [edge,origin,a,b,Ne.symm a,Ne.symm b] at he ⊢

theorem adj_inj (hm : 3 ≤ m) (z : Cell m) : Function.Injective (adj z) := by
  obtain ⟨a,b,c⟩ := residues hm
  rintro ⟨u,i⟩ ⟨v,j⟩ he
  cases u <;> cases v <;> fin_cases i <;> fin_cases j <;>
    simp [adj,diff,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c] at he ⊢

end LinearCycles.Honeycomb.Face
