module

public import LinearCycles.Propagation
public import LinearCycles.FrameStep

/-! Multiply the one-step tests in a moving frame. Products on a fixed
interval disregard the suffix outside that interval. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info
variable {ht : VertexTransitive X} {x y : List (Letter X T)} {i k m n : ℕ}
    {f : ℕ → Observation V → ℝ} {P : Law T}

def productAt (ht : VertexTransitive X) (e : V) (g : Aut X) (z : V)
    (f : ℕ → Observation V → ℝ) (i n : ℕ) (x : List (Letter X T)) :=
  ∏ k ∈ range n, f k (g • position ht e (i+k) x,g • mid ht e (i+k) x,z)

section
omit [Fintype V] [Fintype T]
variable (ht : VertexTransitive X) (e : V) (g : Aut X) (z : V)
    (f : ℕ → Observation V → ℝ)

theorem product_nn (hf : ∀ k < n, ∀ a, 0 ≤ f k a) (i : ℕ) (x : List (Letter X T)) :
    0 ≤ productAt ht e g z f i n x :=
  prod_nonneg fun _ hk => hf _ (mem_range.mp hk) _

theorem product_cons (a : Letter X T) (x : List (Letter X T)) (n : ℕ) :
    productAt ht e g z f 0 (n+1) (a::x) =
      f 0 (g • e,g • a.1.1.1,z) * productAt ht e (g*step ht e a) z (following f) 0 n x := by
  unfold productAt
  rw [prod_range_succ']
  simp only [Nat.zero_add,position_zero,mid_cons,position_succ,mid_succ,following,mul_smul]
  exact mul_comm _ _

theorem product_pre (hn : n ≤ x.length) (y : List (Letter X T)) :
    productAt ht e g z f 0 n (x++y) = productAt ht e g z f 0 n x := by
  refine prod_congr rfl fun k hk => ?_
  have hh := (mem_range.mp hk).trans_le hn
  rw [Nat.zero_add,position_pre ht e _ hh.le,mid_pre ht e _ hh]

theorem product_skip (x y : List (Letter X T)) (n : ℕ) :
    productAt ht e g z f x.length n (x++y) =
      productAt ht e (g*frame ht e x) z f 0 n y := by
  exact prod_congr rfl fun k _ => by rw [position_prefix,mid_prefix,Nat.zero_add,mul_smul,mul_smul]

theorem product_part (x : List (Letter X T)) {j : ℕ}
    (hi : i+n ≤ j) (hj : j ≤ x.length) :
    productAt ht e g z f i n x =
      productAt ht e (g*frame ht e (x.take i)) z f 0 n (part x i j) := by
  let t := x.take i
  let y := part x i j
  have he : t.length = i := by simp [t,List.length_take,min_eq_left (by omega : i ≤ x.length)]
  have hh : t ++ (y ++ x.drop j) = x := by
    rw [← List.append_assoc,show t++y=x.take j from cut_prefix x (by omega),List.take_append_drop]
  calc
    _ = productAt ht e g z f t.length n (t++(y++x.drop j)) := by rw [he,hh]
    _ = _ := by
      rw [product_skip]
      exact product_pre ht e _ _ _ (by unfold y; rw [part_length _ _ hj]; omega) _
end

end LinearCycles.Pieces
end
