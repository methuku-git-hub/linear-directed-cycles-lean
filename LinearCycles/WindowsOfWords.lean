module

public import LinearCycles.IntervalTests

/-! Translation of interval products to subwords. The proper subinterval
product excludes just the whole nonempty word. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {x y z : List A} {a b i j n k : ℕ} {f : List A → ℝ}

def part (x : List A) (a b : ℕ) := (x.take b).drop a

theorem part_length (x : List A) (a : ℕ) (h : b ≤ x.length) :
    (part x a b).length = b-a := by simp [part,min_eq_left h]

theorem part_part (x : List A) (ha : a ≤ b) (hj : j ≤ b-a) (i : ℕ) :
    part (part x a b) i j = part x (a+i) (a+j) := by
  simp only [part,List.take_drop,List.take_take,List.drop_drop,min_eq_left
    (show a+j ≤ b by omega)]

def factors (f : List A → ℝ) (x : List A) (i : Index) := f (part x i.1 i.2)

def weight (f : List A → ℝ) (x : List A) := mass (factors f x) 0 x.length
def strict (f : List A → ℝ) (x : List A) := internal (factors f x) 0 x.length
def debt (f : List A → ℝ) (x : List A) := (1-f x) * strict f x

theorem shift (f : List A → ℝ) (x : List A) (ha : a ≤ b) (hb : b ≤ x.length)
    (q : Index → Prop) [DecidablePred q] :
    (∏ i ∈ (inside 0 (part x a b).length).filter (fun i => q (a+i.1,a+i.2)),
      factors f (part x a b) i) = ∏ i ∈ (inside a b).filter q, factors f x i := by
  rw [part_length _ _ hb]
  apply prod_bij (fun i _ => (a+i.1,a+i.2))
  · intro i hi
    simp only [mem_filter,mem_inside] at *
    exact ⟨by omega,hi.2⟩
  · intro i _ j _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  · intro i hi
    simp only [mem_filter,mem_inside] at hi
    refine ⟨(i.1-a,i.2-a),?_,?_⟩
    · simp only [mem_filter,mem_inside,Nat.add_sub_of_le hi.1.1,
        Nat.add_sub_of_le (hi.1.1.trans hi.1.2.1.le)]
      exact ⟨by omega,hi.2⟩
    exact Prod.ext (by simp; omega) (by simp; omega)
  intro i hi
  simp only [mem_filter,mem_inside] at hi
  exact congrArg f (part_part x ha hi.1.2.2 i.1)

theorem weight_part (f : List A → ℝ) (x : List A) (ha : a ≤ b) (hb : b ≤ x.length) :
    weight f (part x a b) = mass (factors f x) a b := by
  simpa only [weight,mass,filter_true_of_mem (fun _ _ => trivial)]
    using shift f x ha hb (fun _ => True)

theorem strict_part (f : List A → ℝ) (x : List A) (ha : a ≤ b) (hb : b ≤ x.length) :
    strict f (part x a b) = internal (factors f x) a b := by
  have h := shift f x ha hb (fun i => i ≠ (a,b))
  unfold strict internal
  rw [← show (inside a b).filter (fun i => i ≠ (a,b)) = (inside a b).erase (a,b) by
    ext; simp [and_comm]]
  rw [← h]
  apply prod_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,mem_erase,part_length _ _ hb,Ne,Prod.ext_iff,mem_inside]
  omega

theorem debt_part (f : List A → ℝ) (x : List A) (ha : a ≤ b) (hb : b ≤ x.length) :
    debt f (part x a b) = charge (factors f x) a b := by
  rw [debt,strict_part _ _ ha hb]; rfl

theorem weight_factor (f : List A → ℝ) (h : 0 < x.length) :
    weight f x = f x * strict f x := by
  have hm : (0,x.length) ∈ inside 0 x.length := mem_inside.mpr ⟨le_rfl,h,le_rfl⟩
  rw [weight,mass,← mul_prod_erase _ _ hm,strict,internal]
  simp [factors,part]

end LinearCycles.Intervals
end
