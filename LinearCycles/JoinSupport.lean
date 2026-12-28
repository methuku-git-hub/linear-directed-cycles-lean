module

public import LinearCycles.SavedHit

/-! The artificially tagged trajectory has raw support. Positivity of the proper interval product suffices for logarithmic scores on all subintervals used by the predecessor test. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}

variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}
variable {K₁ K₂ : Kernel V} {q₀ : ℕ} {o v₀ y₀ : V}
variable {J : p.sizes} {z' : List (Letters X p)}

theorem set_supported {A : Type} [Fintype A] {x : List (A × T)}
    (P : Law A) (Q : Law T) (hx : ∀ a ∈ x, (tensor P Q).mass a ≠ 0) {t : T} (hp : Q.mass t ≠ 0) :
    ∀ a ∈ setTag t x, (tensor P Q).mass a ≠ 0 := by
  induction x using List.reverseRecOn with
  | nil => simp [setTag]
  | append_singleton x a _ =>
    rcases a with ⟨b,u⟩
    rw [setTag_end]
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hx _ (List.mem_append.mpr (Or.inl h))
    rw [List.mem_singleton.mp h]
    exact mul_ne_zero (left_ne_zero_of_mul (hx (b,u) (by simp))) hp

theorem join_raw (hp : 0 < J.val) (hx : (model ht e p w).Possible x)
    (hr : (model ht e p w).Possible r') (hy : (model ht e p w).Possible y) :
    ∀ a ∈ joinedWord J x r' ++ y, (model ht e p w).law.mass a ≠ 0 := by
  have hJ : p.tags.mass (some J) ≠ 0 := by
    change 1/(J.val:ℝ)^p.power ≠ 0
    positivity
  let Q := tensor (pairLaw ht e p.radius w) (Tests.flat (Aut X))
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · rcases List.mem_append.mp h with h|h
    · exact set_supported Q p.tags hx.2 hJ a h
    exact set_supported Q p.tags hr.2 hJ a h
  exact hy.2 a h

theorem proper_saved (hb : D.Before ε R) (hx : strict D.test x ≠ 0)
    (h : ∀ a ∈ x, D.law.mass a ≠ 0) (hi : 0 < i) (hj : i ≤ j) (hl : j ≤ x.length)
    (hR : j ≤ R) : 0 < D.saved (j-i) (D.last (part x i j)) := by
  have hp : weight D.test (part x i j) ≠ 0 := by
    rw [weight_part D.test x hj hl]
    refine prod_ne_zero_iff.mpr fun k hm => ?_
    have hu : k ∈ (inside 0 x.length).erase (0,x.length) := by
      simp only [mem_erase,mem_inside,Ne,Prod.ext_iff] at *
      omega
    exact fun he => hx (prod_eq_zero hu he)
  have hh := D.entry_pos (D.part_letters h i j) hp
  rw [part_length _ _ hl] at hh
  exact div_pos hh (hb _ (by omega)).1

theorem join_saved (hp : 0 < J.val) (hx : (model ht e p w).Possible x)
    (hr : (model ht e p w).Possible r') (hy : (model ht e p w).Possible y)
    (hb : (model ht e p w).Before ε R) (hj : intact ht e p w J x r' y)
    (hi : i+1 ≤ N) (hl : N ≤ (joinedWord J x r' ++ y).length) (hn : N ≤ R) :
    ∀ j ≤ i, let D := model ht e p w
      0 < D.saved (N-(j+1)) (D.last (part (joinedWord J x r' ++ y) (j+1) N)) := by
  intro j hj'
  have ht' := lt_of_lt_of_le (mul_pos (mul_pos hx.1 hr.1) hy.1) hj
  exact proper_saved hb ht'.ne' (join_raw hp hx hr hy) (Nat.succ_pos _) (by omega) hl hn

end LinearCycles.Pieces
end
