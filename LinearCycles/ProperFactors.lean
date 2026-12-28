module

public import LinearCycles.SplitInduction

/-! Proper interval factors at the new length. Their product is bounded
by the independent factors on either side of any interior split. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {x y z : List A} {a b i j n k : ℕ} {f : List A → ℝ}

theorem strict_upper (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hk : 0 < k) (hk' : k < x.length) :
    strict f x ≤ weight f (part x 0 k) * weight f (part x k x.length) := by
  rw [weight_part _ _ (Nat.zero_le k) hk'.le,weight_part _ _ hk'.le le_rfl]
  unfold strict internal mass
  rw [← prod_union (apart le_rfl)]
  refine prod_anti_set_of_le_one₀ (fun _ => (hf _).1) (fun _ => (hf _).2) ?_
  intro i hi
  simp only [mem_union,mem_inside,mem_erase,Ne,Prod.ext_iff] at hi ⊢
  omega

theorem proper_length {i : Index} (h : i ∈ (inside 0 x.length).erase (0,x.length)) :
    (part x i.1 i.2).length < x.length := by
  simp only [mem_erase,mem_inside,Ne,Prod.ext_iff] at h
  rw [part_length _ _ h.2.2.2]; omega

theorem strict_congr {g : List A → ℝ} (h : ∀ y, y.length < x.length → f y = g y) :
    strict f x = strict g x :=
  prod_congr rfl fun _ hi => h _ (proper_length hi)

theorem weight_congr {g : List A → ℝ} (h : ∀ y, y.length ≤ x.length → f y = g y) :
    weight f x = weight g x := by
  refine prod_congr rfl fun i hi => h _ ?_
  rw [part_length _ _ (mem_inside.mp hi).2.2]
  exact (Nat.sub_le _ _).trans (mem_inside.mp hi).2.2

theorem weight_mem (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : List A) :
    0 ≤ weight f x ∧ weight f x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (hf _).1,prod_le_one₀ (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)⟩

theorem strict_mem (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : List A) :
    0 ≤ strict f x ∧ strict f x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (hf _).1,prod_le_one₀ (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)⟩

variable [Fintype A] (P : Law A) {g : List A → ℝ}

theorem total_congr (h : ∀ x, x.length ≤ n → f x = g x) :
    total P f n = total P g n :=
  avg_congr P fun _ hx => weight_congr fun _ hy => h _ (by omega)

theorem cost_congr (h : ∀ x, x.length ≤ n → f x = g x) :
    cost P f n = cost P g n := by
  apply avg_congr
  intro x hx
  rw [debt,debt,h _ hx.le,strict_congr (g := g) (fun _ hy => h _ (by omega))]

theorem paid_congr {r : ℕ → ℝ} (h : ∀ x, x.length ≤ n → f x = g x)
    (hp : Paid P f r n) : Paid P g r n := by
  intro k hk hk'
  rw [← cost_congr P h,← total_congr (f := f) P (fun _ he => h _ (he.trans hk'.le)),
    ← total_congr (f := f) P (fun _ he => h _ (he.trans (Nat.sub_le n k)))]
  exact hp k hk hk'

end LinearCycles.Intervals
end
