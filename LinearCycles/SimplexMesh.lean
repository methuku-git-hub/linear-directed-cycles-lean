module

public import LinearCycles.Shrink

/-! At sufficiently fine resolution the fully colored simplex gives
a point close to a witness of each label. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

variable {l s t : List (I → ℝ)} {i : I} {b d : ℝ}

variable [Fintype I]

def extreme (i : I) (j : I) : ℝ := if j = i then 1 else 0

theorem valid_vertex (i : I) : extreme i ∈ domain I := by
  constructor
  · intro j; unfold extreme; split <;> norm_num
  simp [extreme]

theorem valid_mesh {n : ℕ} {L : List I} (h : Mesh center n (L.map extreme) t) :
    ∀ x ∈ t, x ∈ domain I := by
  refine h.all (P := fun x => x ∈ domain I) ?_ (fun _ => center_simplex)
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact valid_vertex i

theorem valid_colors (c : (I → ℝ) → I) (hc : ∀ x ∈ domain I, 0 < x (c x)) :
    Sperner c extreme center := by
  intro n L t h a ha
  by_contra hn
  have he : ∀ x ∈ t, x (c a) = 0 := by
    refine h.all (P := fun x => x (c a) = 0) ?_ ?_
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact ite_eq_right (show c a ≠ i from fun hh => hn (hh.symm ▸ hi))
    intro s _ hs
    simp [center,total_missing hs]
  exact (hc a (valid_mesh h a ha)).ne' (he a ha)

omit [Fintype I] in
theorem initial_diameter (L : List I) : Narrow (L.map extreme) 1 := by
  intro a ha b hb i
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
  unfold extreme
  split <;> split <;> norm_num

theorem close_labels [Nonempty I] (c : (I → ℝ) → I) (hc : ∀ x ∈ domain I, 0 < x (c x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ domain I, ∀ i, ∃ y ∈ domain I, dist x y < ε ∧ c y = i := by
  let N := (Fintype.card I : ℝ)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := I)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε
    (show 1-1/N < 1 by
      have : 0 < N := by linarith
      exact sub_lt_self _ (by positivity))
  obtain ⟨t,ht,hs⟩ := (valid_colors c hc).full n
  have hd := ht.shrink hN (by simp [N]) (initial_diameter _) zero_le_one
  obtain ⟨x,hx,_⟩ := hs (Classical.arbitrary I)
  refine ⟨x,valid_mesh ht _ hx,?_⟩
  intro i
  obtain ⟨y,hy,hc⟩ := hs i
  refine ⟨y,valid_mesh ht _ hy,(dist_pi_lt_iff hε).mpr ?_,hc⟩
  intro j
  rw [Real.dist_eq]
  exact (hd x hx y hy j).trans_lt (by rwa [mul_one])

end LinearCycles.Subdivision
end
