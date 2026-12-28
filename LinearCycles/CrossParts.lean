module

public import LinearCycles.ProperFactors
public import LinearCycles.FinalTag

/-! A decrease of the product at a join has a witness consisting of a nonempty suffix on the left and a nonempty prefix on the right. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A T : Type} {x y z : List A} {i j : ℕ} {f : List A → ℝ}

theorem mass_join (h : ∀ i < x.length, ∀ j < y.length, f (x.drop i ++ y.take (j+1)) = 1) :
    weight f (x++y) = weight f x * weight f y := by
  let F := factors f (x++y)
  have he : x.length ≤ (x++y).length := by simp
  have h₁ : weight f x = mass F 0 x.length := by
    simpa only [part,List.drop_zero,List.take_left] using weight_part f (x++y) (Nat.zero_le _) he
  have h₂ : weight f y = mass F x.length (x++y).length := by
    simpa only [part,List.take_length,List.drop_left] using weight_part f (x++y) he le_rfl
  have hh : ∏ q ∈ crossing 0 x.length (x++y).length, F q = 1 := by
    apply prod_eq_one
    rintro ⟨i,j⟩ hq
    simp only [mem_crossing,List.length_append] at hq
    change f (part (x++y) i j) = 1
    rw [part,List.take_append,List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega),show j-x.length = j-x.length-1+1 by omega]
    exact h _ (by omega) _ (by omega)
  rw [h₁,h₂]
  change mass F 0 (x++y).length = _
  unfold mass
  rw [← separate (Nat.zero_le _) he,prod_union proper,prod_union (apart le_rfl),hh,mul_one]

theorem weight_le_strict (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : List A) :
    weight f x ≤ strict f x :=
  prod_anti_set_of_le_one₀ (fun _ => (hf _).1) (fun _ => (hf _).2) (erase_subset _ _)

theorem FreeTag.prefix_end {B : Type} {F : List (A × T) → B} (h : FreeTag F)
    (x y : List (A × T)) (t : T) (j : ℕ) :
    F (x ++ (setTag t y).take j) = F (x ++ y.take j) := by
  induction y using List.reverseRecOn with
  | nil => rfl
  | append_singleton y a _ =>
    rcases a with ⟨b,u⟩
    rw [setTag_end]
    by_cases hj : j ≤ y.length
    · rw [List.take_append_of_le_length hj,List.take_append_of_le_length hj]
    rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by simp; omega),
      ← List.append_assoc,← List.append_assoc,h (x++y)]

end LinearCycles.Intervals
end
