module

public import LinearCycles.TagSpacing
public import LinearCycles.RecursiveTest

/-! Tags on a word of n pieces have indices 0 through n−2. A word with
positive provisional weight satisfies every spacing constraint. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {B : Finset ℕ} {tag : A → ℕ} {x : List A} {H a b i j k : ℕ}

def atTag (tag : A → ℕ) (x : List A) (i : ℕ) : ℕ :=
  match part x i (i+1) with
    | [a] => tag a
    | _ => 0

def taxSum (tag : A → ℕ) (x : List A) :=
  ∑ i ∈ range (x.length-1), (atTag tag x i : ℝ)

theorem tag_in {a : ℕ} (h : ∀ u, tag u = 0 ∨ tag u ∈ B) :
    atTag tag x a = 0 ∨ atTag tag x a ∈ B := by
  unfold atTag; split
  · exact h _
  exact Or.inl rfl

theorem tag_part (ha : a ≤ b) (hi : a+i < b) :
    atTag tag (part x a b) i = atTag tag x (a+i) := by
  unfold atTag
  rw [part_part _ ha (by omega),← add_assoc]

theorem high_flag (hh : 0 < H) (hi : H ≤ atTag tag x i) :
    flag (large tag H) (part x (i-0) (i-0+1)) = 1 := by
  rw [Nat.sub_zero,flag]
  apply ite_eq_left
  unfold atTag at hi
  split at hi
  next u h => exact ⟨u,h,hi⟩
  omega

def Safe (B : Finset ℕ) (tag : A → ℕ) (x : List A) :=
  ∀ a b, a < b → b ≤ x.length → spacing B tag (part x a b) ≠ 0

theorem safe_sub (h : Safe B tag x) (ha : a ≤ b) (hb : b ≤ x.length) :
    Safe B tag (part x a b) := by
  intro i j hij hj
  rw [part_length _ _ hb] at hj
  rw [part_part _ ha hj]
  exact h _ _ (by omega) (by omega)

theorem safe_prior [Fintype A] {V : Type} {D : Model A V}
    (he : ∀ y, D.early y ≠ 0 → spacing B tag y ≠ 0)
    (h : D.pre D.test x ≠ 0) : Safe B tag x := by
  intro a b hab hb
  by_cases hz : (a,b) = (0,x.length)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    simpa [part] using he x (right_ne_zero_of_mul h)
  have hi : (a,b) ∈ (inside 0 x.length).erase (0,x.length) :=
    mem_erase.mpr ⟨hz,mem_inside.mpr ⟨Nat.zero_le _,hab,hb⟩⟩
  have hn : D.test (part x a b) ≠ 0 := fun ht =>
    left_ne_zero_of_mul h (prod_eq_zero hi ht)
  rw [D.test_eq] at hn
  exact he _ (left_ne_zero_of_mul hn)

theorem no_triple (h : Safe B tag x) (hh : 0 < H) (hH : H ∈ B)
    (hij : i < j) (hjk : j < k) (hk : k < x.length-1) (hd : k-i ≤ H^10)
    (h₁ : H ≤ atTag tag x i) (h₂ : H ≤ atTag tag x j) (h₃ : H ≤ atTag tag x k) : False := by
  let y := part x i (k+2)
  have hy : y.length = k+2-i := part_length _ _ (by omega)
  have hv : Violation B tag y := by
    let S := ({0,j-i,k-i} : Finset ℕ)
    have hs : S ∈ (range (y.length-1)).powersetCard 3 := by
      rw [mem_powersetCard]
      constructor
      · intro l hl
        simp only [S,mem_insert,mem_singleton] at hl
        rw [mem_range]; omega
      simp [S,show j-i ≠ k-i by omega,show 0 ≠ j-i by omega,show 0 ≠ k-i by omega]
    refine ⟨H,mem_filter.mpr ⟨hH,by omega⟩,S,hs,by simp [S],?_,?_⟩
    · rw [show y.length-2 = k-i by omega]; simp [S]
    refine prod_eq_one fun l hl => high_flag hh ?_
    simp only [S,mem_insert,mem_singleton] at hl
    unfold y
    rw [tag_part (by omega) (by omega)]
    rcases hl with rfl|rfl|rfl
    · exact h₁
    · rwa [Nat.add_sub_of_le hij.le]
    rwa [Nat.add_sub_of_le (hij.trans hjk).le]
  exact h i (k+2) (by omega) (by omega) (ite_eq_left hv)

end LinearCycles.Intervals
end
