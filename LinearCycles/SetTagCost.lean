module

public import LinearCycles.FreeBoundary

/-! Under the independent letters, forcing a final tag costs at most the reciprocal of its raw probability. This bound also works for the empty word. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable {A : Type} [Fintype A] {p : Plan} {ht : VertexTransitive X} {n : ℕ}

theorem tensor_mean (P : Law A) (Q : Law T) (F : A × T → ℝ) :
    (tensor P Q).mean F = P.mean (fun a => Q.mean (fun t => F (a,t))) := by
  rw [Law.mean,Fintype.sum_prod_type]
  simp only [tensor,Law.mean,mul_sum,mul_assoc]

theorem fixed_letter (P : Law A) (Q : Law T) (t : T)
    (F : A × T → ℝ) (hf : ∀ a, 0 ≤ F a) :
    Q.mass t * (tensor P Q).mean (fun a => F (a.1,t)) ≤ (tensor P Q).mean F := by
  rw [first_avg P Q (fun a => F (a,t)),tensor_mean,← P.scale]
  apply P.mono
  exact fun a => single_le_sum (f := fun u => Q.mass u * F (a,u))
    (fun _ _ => mul_nonneg (Q.nonneg _) (hf _)) (mem_univ t)

theorem set_tag_cost (P : Law A) (Q : Law T) (t : T) (n : ℕ)
    (F : List (A × T) → ℝ) (hf : ∀ x, 0 ≤ F x) :
    Q.mass t * avg (tensor P Q) n (fun x => F (setTag t x)) ≤ avg (tensor P Q) n F := by
  cases n with
  | zero =>
    have hh : Q.mass t ≤ 1 :=
      (single_le_sum (f := Q.mass) (fun _ _ => Q.nonneg _) (mem_univ t)).trans_eq Q.norm
    have he : avg (tensor P Q) 0 (fun x => F (setTag t x)) = avg (tensor P Q) 0 F :=
      avg_congr _ fun x hx => by rw [List.length_eq_zero_iff.mp hx]; rfl
    rw [he]
    exact mul_le_of_le_one_left (avg_nonneg _ fun _ _ => hf _) hh
  | succ n =>
    rw [avg_append,avg_append,← avg_scale]
    apply avg_mono
    intro x _
    rw [singleton_avg,singleton_avg]
    simp_rw [show ∀ a : A × T, setTag t (x++[a]) = x++[(a.1,t)] by
      rintro ⟨a,u⟩; exact setTag_end x a u t]
    exact fixed_letter P Q t (fun a => F (x++[a])) (fun _ => hf _)

theorem seam_cost (ht : VertexTransitive X) (e : V) (p : Plan) (q : Edge X → ℝ)
    (H : p.sizes) (n : ℕ) (F : List (Letters X p) → ℝ) (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p q
    1/(H.val:ℝ)^p.power * avg D.law n
      (fun x => weight D.test x * F (setTag (some H) x)) ≤ avg D.law n (insertTest D.test F) := by
  let D := model ht e p q
  have hh := set_tag_cost (tensor (pairLaw ht e p.radius q) (Tests.flat (Aut X))) p.tags
    (some H) n (insertTest D.test F) (fun x => mul_nonneg (weight_mem D.test_unit _).1 (hf x))
  have hw : FreeTag (weight D.test) := free_weight ht e p q
  simp only [insertTest,hw.set] at hh
  exact hh

end LinearCycles.Pieces
end
