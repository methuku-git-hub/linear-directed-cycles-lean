module

public import LinearCycles.SumBox
public import LinearCycles.ReversePrice

/-! Sum the reference prices over any set of feasible exteriors with prescribed lengths. One factor counts internal tag sums, and both word sums are bounded by one. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}
variable {E : Outside X p}

theorem Outside.price_nn (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (k : ℕ)
    (E : Outside X p) : 0 ≤ E.price ht e w k := by
  let D := model ht e p w
  exact mul_nonneg (mul_nonneg (mul_nonneg (D.word_nn _) (D.word_nn _)) (p.tags.nonneg _))
    (exp_pos _).le

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.initial_price (hk : 0 < k) (h : i+k+j = R) (S : Finset (Outside X p))
    (hs : ∀ E ∈ S, ∃ z : Word X p R, ((model ht e p w).terminalLaw R).mass z ≠ 0 ∧
      exterior ht e i j (List.ofFn z) = E) :
    ∑ E ∈ S, E.price ht e w k ≤ (2*(R:ℝ)+2) * exp (2*((i:ℝ)+j)+1) := by
  let D := model ht e p w
  let P := s.finalLaw
  let L₁ := S.image Outside.left
  let L₂ := S.image Outside.right
  let T := exp (2*((i:ℝ)+j)+1)
  have he (E : Outside X p) (hE : E ∈ S) : E.left.length = i ∧ E.right.length = j := by
    obtain ⟨z,_,rfl⟩ := hs E hE
    exact outside_lengths ht e (by simp only [List.length_ofFn]; omega)
  have hl := s.forward_price (by omega : i < R) L₁ (by
    intro x hx
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hx
    exact (he E hE).1)
  have hr := s.reverse_price (by omega : j < R) L₂ (by
    intro z hz
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hz
    exact (he E hE).2) P
  let F := fun (a : ℕ × List (Letters X p) × Option p.sizes) (b : V × List (Letters X p)) =>
    (D.wordProb a.2.1 * p.tags.mass a.2.2) *
      (D.wordProb b.2 * P.mass (shift ht e b.1 • endpoint ht e b.2)) * T
  let U := Finset.range (2*R+2) ×ˢ L₁ ×ˢ (univ : Finset (Option p.sizes))
  let W := (univ : Finset V) ×ˢ L₂
  refine (sum_box U W (fun E : Outside X p => (E.cost,E.left,E.seam))
    (fun E => (E.base,E.right)) F ?_ ?_ ?_).trans ?_
  · exact fun _ _ _ _ => mul_nonneg (mul_nonneg (mul_nonneg (D.word_nn _) (p.tags.nonneg _))
      (mul_nonneg (D.word_nn _) (P.nonneg _))) (exp_pos _).le
  · rintro ⟨x,b,y,a,m⟩ _ ⟨x',b',y',a',m'⟩ _ h₁ h₂
    simp only [Prod.mk.injEq] at h₁ h₂
    obtain ⟨rfl,rfl,rfl⟩ := h₁
    obtain ⟨rfl,rfl⟩ := h₂
    rfl
  · intro E hE
    obtain ⟨z,hz,he⟩ := hs E hE
    obtain ⟨hm,hh⟩ := s.outside_score hz h he
    refine ⟨mem_product.mpr ⟨mem_range.mpr hm,mem_product.mpr
      ⟨mem_image_of_mem _ hE,mem_univ _⟩⟩,mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hE⟩,?_⟩
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg (D.word_nn E.left)
      (D.word_nn E.right)) (p.tags.nonneg E.seam))).trans_eq ?_
    simp only [F,T,P,Outside.target]
    ring
  simp only [U,W,F,sum_product,← Finset.sum_mul,← Finset.mul_sum,p.tags.norm,mul_one,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hn : 0 ≤ ∑ x ∈ L₁, D.wordProb x := sum_nonneg fun _ _ => D.word_nn _
  have ht₁ : 0 ≤ T := (exp_pos _).le
  have hh := (mul_le_of_le_one_right hn hr).trans hl
  rw [mul_assoc (2*(R:ℝ)+2),mul_assoc (2*(R:ℝ)+2)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht₁ hh) (by positivity : 0 ≤ 2*(R:ℝ)+2)

end LinearCycles.Pieces
end
