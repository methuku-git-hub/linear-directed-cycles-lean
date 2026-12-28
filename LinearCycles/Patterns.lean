module

public import LinearCycles.Switching

/-! Avoiding forbidden patterns in permutations that match arrivals with
exits. The weight of an event of size k can be taken to be t^(-k). -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]
variable {V I : Type} [Fintype I] (src dst : E → V) (B : I → Finset (E × E))

def around (p : E × E) : Finset I :=
  univ.filter fun j => ∃ q ∈ B j, touches p q

def adjacent (i : I) : Finset I := (B i).biUnion (around B)

omit [Fintype E] [Fintype I] in
theorem sum_charge {α β : Type} (C : Finset α) (F : α → Finset β)
    (w : β → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ j ∈ C.biUnion F, w j ≤ ∑ p ∈ C, ∑ j ∈ F p, w j := by
  let S := C.biUnion F
  calc
    _ ≤ ∑ j ∈ S, ∑ p ∈ C, if j ∈ F p then w j else 0 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hj
      apply le_trans (b := if j ∈ F p then w j else 0) (by simp [hj])
      exact single_le_sum (f := fun q => if j ∈ F q then w j else 0)
        (fun _ _ => by split <;> simp [hw]) hp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter]
      congr 1
      exact filter_mem_eq_inter.trans (inter_eq_right.mpr
        (fun _ hj => mem_biUnion.mpr ⟨p,hp,hj⟩))

def perms := univ.filter fun σ : Perm E => ∀ i, src (σ i) = dst i

theorem closed (T : Finset I) (i : I) (hd : Disjoint T (adjacent B i)) :
    ∀ p ∈ B i, switches (Lopsided.left (perms src dst) (fun j => sends (B j)) T) src p := by
  intro p hp π hπ he y hy
  rw [Lopsided.mem_left] at hπ ⊢
  refine ⟨mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩,fun j hj => ?_⟩
  · rw [Perm.mul_apply,← (mem_filter.mp hπ.1).2 x]
    by_cases h : π x = p.2
    · rw [h,swap_apply_left,hy]
    by_cases h' : π x = y
    · rw [h',swap_apply_right,hy]
    rw [swap_apply_of_ne_of_ne h h']
  exact avoids_switch _ (hπ.2 j hj) he y (fun q hq ht =>
    disjoint_left.mp hd hj (mem_biUnion.mpr
      ⟨p,hp,mem_filter.mpr ⟨mem_univ _,q,hq,ht⟩⟩))

theorem avoid_patterns (π : Perm E) (hπ : ∀ i, src (π i) = dst i)
    (t : ℕ) (ht : 0 < t)
    (hm : ∀ i, ∀ p ∈ B i, t + (B i).card ≤ (exits src (src p.2)).card + 1)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ 1/4)
    (hu : ∀ i, 1 ≤ w i * (t : ℝ) ^ (B i).card)
    (hl : ∀ i, ∑ p ∈ B i, ∑ j ∈ around B p, w j ≤ 1/4) :
    ∃ σ : Perm E, (∀ i, src (σ i) = dst i) ∧ ∀ j, ¬sends (B j) σ := by
  have hp : (perms src dst).Nonempty := ⟨π,mem_filter.mpr ⟨mem_univ _,hπ⟩⟩
  have hn (i : I) : ∑ j ∈ adjacent B i, w j ≤ 1/4 :=
    (sum_charge (B i) (around B) w hw).trans (hl i)
  suffices ∃ σ ∈ perms src dst, ∀ j, ¬sends (B j) σ by
    obtain ⟨σ,h₁,h₂⟩ := this
    exact ⟨σ,(mem_filter.mp h₁).2,h₂⟩
  apply Lopsided.choice _ (fun i => sends (B i)) hp (adjacent B) w hw hb hn
  intro i T _ hd
  let S := Lopsided.left (perms src dst) (fun i => sends (B i)) T
  have hc : ((S.filter (sends (B i))).card : ℝ) * (t : ℝ) ^ (B i).card ≤ S.card := by
    exact_mod_cast pattern_bound src S t (B i) (closed src dst B T i hd) (hm i)
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ) ^ (B i).card by positivity)
  exact hc.trans (by rw [mul_right_comm]; exact le_mul_of_one_le_left (by positivity) (hu i))

end LinearCycles.Tour
end
