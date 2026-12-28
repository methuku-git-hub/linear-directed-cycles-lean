module

public import LinearCycles.FaceCoordinates

/-! Verifying the six possible adjacencies, including the modular seams. -/

@[expose] public section
namespace LinearCycles.Honeycomb.Face
variable {m k : ℕ} [NeZero m]

def modStep (m a b : ℕ) (d : ℤ) : Prop :=
  (b:ℤ) = a+d ∨ (b:ℤ) = a+d-m ∨ (b:ℤ) = a+d+m

def xstep (u : Side) : ℤ :=
  if u.1 then (if u.2 = 0 then 1 else if u.2 = 1 then 0 else -1)
  else (if u.2 = 0 then -1 else if u.2 = 1 then 0 else 1)

def sstep (u : Side) : ℤ :=
  if u.1 then (if u.2 = 1 then 2 else -1)
  else (if u.2 = 1 then -2 else 1)

theorem bump {x y : ZMod m} (d : ℕ) (hd : d < m) (h : y = x+d) :
    modStep m x.val y.val d := by
  rw [h,ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt hd]
  have := x.val_lt
  unfold modStep
  by_cases he : x.val+d < m
  · rw [Nat.mod_eq_of_lt he]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : m ≤ x.val+d),Nat.mod_eq_of_lt (by omega : x.val+d-m < m)]
  omega

theorem drop {x y : ZMod m} (d : ℕ) (hd : d < m) (h : y = x-d) :
    modStep m x.val y.val (-(d:ℤ)) := by
  have hh := bump d hd (eq_sub_iff_add_eq.mp h).symm
  unfold modStep at *
  omega

theorem adj_data (hm : 3 ≤ m) (z : Cell m) (u : Side) :
    modStep m (col z) (col (adj z u)) (xstep u) ∧
    modStep m (tone z) (tone (adj z u)) (sstep u) := by
  unfold col tone
  have h1 : 1 < m := by omega
  have h2 : 2 < m := by omega
  rcases u with ⟨b,i⟩
  cases b <;> fin_cases i <;> constructor
  · exact drop 1 h1 (by simp [adj,diff,sub_eq_add_neg])
  · exact bump 1 h1 (by simp [adj,diff,shade]; ring)
  · change modStep _ _ _ 0
    left; simp [adj,diff]
  · exact drop 2 h2 (by simp [adj,diff,shade]; ring)
  · exact bump 1 h1 (by simp [adj,diff])
  · exact bump 1 h1 (by simp [adj,diff,shade]; ring)
  · exact bump 1 h1 (by simp [adj,diff])
  · exact drop 1 h1 (by simp [adj,diff,shade]; ring)
  · change modStep _ _ _ 0
    left; simp [adj,diff]
  · exact bump 2 h2 (by simp [adj,diff,shade]; ring)
  · exact drop 1 h1 (by simp [adj,diff,sub_eq_add_neg])
  · exact drop 1 h1 (by simp [adj,diff,shade]; ring)

omit [NeZero m] in
set_option maxHeartbeats 800000 in
theorem grid_parent (hm : 3 ≤ m) (hk : m = 2*k+1) (x s y t : ℕ)
    (hx : x < m) (hs : s < m) (hy : y < m) (ht : t < m)
    (a : select x s) (nr : ¬ (x = 0 ∧ s = m-1)) (u : Side)
    (h1 : modStep m x y (xstep u)) (h2 : modStep m s t (sstep u)) :
    (select y t ∧ (y < x ∨ y = x ∧
       (if y%2=0 then m-1-t else t) < (if x%2=0 then m-1-s else s))) ↔
       u = parent m x s := by
  rcases u with ⟨b,i⟩
  unfold select at *
  unfold modStep at *
  cases b <;> fin_cases i <;>
    norm_num [sstep,xstep,parent] at h1 h2 ⊢ <;>
    split_ifs <;> simp <;> omega

theorem parent_iff (hm : 3 ≤ m) (hk : m = 2*k+1) {z : Cell m} (hz : z ∈ tree m)
    (hn : ¬ Root z) (u : Side) :
    adj z u ∈ tree m ∧ key (adj z u) < key z ↔ u = parent m (col z) (tone z) := by
  rw [in_tree,key,key,Prod.Lex.toLex_lt_toLex]
  exact grid_parent hm hk _ _ _ _ z.1.val_lt (shade z).val_lt (adj z u).1.val_lt
    (shade (adj z u)).val_lt (in_tree _ |>.mp hz) hn u (adj_data hm z u).1 (adj_data hm z u).2

end LinearCycles.Honeycomb.Face
