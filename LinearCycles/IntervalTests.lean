module

public import LinearCycles.OrderedLoss

/-! Index all nonempty intervals by their boundary pair. The intervals
are counted once, including those of length one and those ending at a cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

abbrev Index := ℕ × ℕ
def inside (a b : ℕ) : Finset Index := (Icc a b ×ˢ Icc a b).filter fun i => i.1 < i.2
def crossing (a k b : ℕ) : Finset Index := Ico a k ×ˢ Ioc k b
def rank (i : Index) := i.2 - i.1
def earlier (a b : ℕ) (i : Index) :=
  (inside a i.1 ∪ inside i.2 b) ∪ (inside i.1 i.2).erase i

variable {a b k : ℕ} {i : Index}

@[simp] theorem mem_inside : i ∈ inside a b ↔ a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b := by
  simp only [inside,mem_filter,mem_product,mem_Icc]
  omega

@[simp] theorem mem_crossing :
    i ∈ crossing a k b ↔ a ≤ i.1 ∧ i.1 < k ∧ k < i.2 ∧ i.2 ≤ b := by
  simp [crossing,and_assoc]

theorem separate (h : a ≤ k) (h' : k ≤ b) :
    inside a k ∪ inside k b ∪ crossing a k b = inside a b := by
  ext i
  simp only [mem_union,mem_inside,mem_crossing]
  omega

theorem apart {c d : ℕ} (h : b ≤ c) : Disjoint (inside a b) (inside c d) := by
  rw [disjoint_left]
  intro i hi hj
  simp only [mem_inside] at hi hj
  omega

theorem proper : Disjoint (inside a k ∪ inside k b) (crossing a k b) := by
  rw [disjoint_left]
  intro i hi hj
  simp only [mem_union,mem_inside,mem_crossing] at hi hj
  omega

theorem history (hi : i ∈ crossing a k b) {j : Index} (hj : j ∈ earlier a b i) :
    j ∈ inside a k ∪ inside k b ∨ j ∈ crossing a k b ∧ rank j < rank i := by
  simp only [mem_crossing,earlier,mem_union,mem_inside,mem_erase,rank,Ne,Prod.ext_iff] at *
  omega

def mass (f : Index → ℝ) (a b : ℕ) := ∏ i ∈ inside a b, f i
def internal (f : Index → ℝ) (a b : ℕ) := ∏ i ∈ (inside a b).erase (a,b), f i
def charge (f : Index → ℝ) (a b : ℕ) := (1 - f (a,b)) * internal f a b

theorem earlier_product (f : Index → ℝ) (h : i.1 ≤ i.2) :
    (∏ j ∈ earlier a b i, f j) = mass f a i.1 * mass f i.2 b * internal f i.1 i.2 := by
  have he : Disjoint (inside a i.1 ∪ inside i.2 b) (inside i.1 i.2) :=
    disjoint_union_left.mpr ⟨apart le_rfl,(apart le_rfl).symm⟩
  rw [earlier,prod_union (he.mono_right (erase_subset _ _)),prod_union (apart h)]
  rfl

theorem mass_split {f : Index → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (h : a ≤ k) (h' : k ≤ b) :
    mass f a k * mass f k b - mass f a b ≤
      ∑ i ∈ crossing a k b, mass f a i.1 * charge f i.1 i.2 * mass f i.2 b := by
  have he := ordered_loss hf rank (earlier a b) (proper (a := a) (k := k) (b := b))
    (fun _ hi _ hj => history hi hj)
  rw [separate h h',prod_union (apart le_rfl)] at he
  refine he.trans_eq (sum_congr rfl fun i hi => ?_)
  have hm := mem_crossing.mp hi
  rw [earlier_product f (by omega),charge]
  ring

theorem mass_upper {f : Index → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (h : a ≤ k) (h' : k ≤ b) : mass f a b ≤ mass f a k * mass f k b := by
  unfold mass
  rw [← prod_union (apart le_rfl)]
  exact prod_anti_set_of_le_one₀ (fun i => (hf i).1) (fun i => (hf i).2)
    (by rw [← separate h h']; exact subset_union_left)

end LinearCycles.Intervals
end
