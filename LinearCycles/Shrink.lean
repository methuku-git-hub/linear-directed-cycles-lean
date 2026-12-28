module

public import LinearCycles.Barycenter

/-! Each barycentric flag contracts coordinatewise diameter by a
uniform factor for simplices of bounded size. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

variable {l s t : List (I → ℝ)} {i : I} {b d : ℝ}

variable {N : ℝ}

theorem Flag.shrink (h : Flag center l t) (hN : 1 ≤ N) (hl : (l.length:ℝ) ≤ N)
    (hd : Narrow l d) (hp : 0 ≤ d) : Narrow t ((1-1/N)*d) := by
  induction h with
  | nil => simp [Narrow]
  | @step l s t hs hn ht ih =>
    have he : l ≠ [] := by intro e; simp [e] at hn
    have hh : 0 < (l.length:ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr he)
    have hr : 0 ≤ 1-1/N := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hN
      |>.trans_eq (by simp))
    have ha : (s.length:ℝ) ≤ N := le_trans (by exact_mod_cast hs.length_le) hl
    have hb : Narrow s d := fun a h b h' => hd _ (hs.subset h) _ (hs.subset h')
    have hx (a) (h : a ∈ t) (i : I) : |a i - center l i| ≤ (1-1/N)*d := by
      obtain ⟨s',hs',hne,rfl⟩ := ht.member h
      exact (center_close (hs'.trans hs) hne he hd hp i).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left
          (one_div_le_one_div_of_le hh hl) _) hp)
    intro a ha' b hb' i
    rcases List.mem_cons.mp ha' with rfl|ha'
    · rcases List.mem_cons.mp hb' with rfl|hb'
      · rw [sub_self,abs_zero]; exact mul_nonneg hr hp
      rw [abs_sub_comm]
      exact hx b hb' i
    rcases List.mem_cons.mp hb' with rfl|hb'
    · exact hx a ha' i
    exact ih ha hb a ha' b hb' i

theorem Mesh.shrink {n : ℕ} (h : Mesh center n l t) (hN : 1 ≤ N)
    (hl : (l.length:ℝ) ≤ N) (hd : Narrow l d) (hp : 0 ≤ d) :
    Narrow t ((1-1/N)^n * d) := by
  induction h generalizing d with
  | refl => simpa using hd
  | step hs ht ih =>
    rw [pow_succ,mul_assoc]
    exact ih (by rw [hs.length]; exact hl) (hs.shrink hN hl hd hp)
      (mul_nonneg (sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num) hN).trans_eq
        (by simp))) hp)

theorem total_missing (h : ∀ a ∈ l, a i = 0) : total l i = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,h a List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),zero_add]

variable [Fintype I]

def domain (I : Type) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem total_simplex (h : ∀ a ∈ l, a ∈ domain I) :
    (∀ i, 0 ≤ total l i) ∧ (∑ i, total l i) = (l.length:ℝ) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨ha,he⟩ := h a List.mem_cons_self
    obtain ⟨hb,hb'⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨fun i => add_nonneg (ha _) (hb _),?_⟩
    simp only [total,sum_add_distrib,he,hb',List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

theorem center_simplex (hl : l ≠ []) (h : ∀ a ∈ l, a ∈ domain I) :
    center l ∈ domain I := by
  obtain ⟨hp,he⟩ := total_simplex h
  refine ⟨fun i => div_nonneg (hp _) (by positivity),?_⟩
  simp only [center,← sum_div,he]
  exact div_self (Nat.cast_pos.mpr (List.length_pos_iff.mpr hl)).ne'

end LinearCycles.Subdivision
end
