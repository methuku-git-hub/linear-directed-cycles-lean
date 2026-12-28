module

public import LinearCycles.CrossParts
public import LinearCycles.InfoWitness
public import LinearCycles.PassingJoins

/-! Classify the witnesses for a loss at a join. There is no restriction on the middle length, so a single join is included. -/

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

inductive Across (J : p.sizes) (x r y : List (Letters X p)) : List (Letters X p) → Prop
  | first {i j : ℕ} (hi : i < x.length) (hj : j < r.length) :
      Across J x r y (setTag (some J) (x.drop i) ++ r.take (j+1))
  | last {i j : ℕ} (hi : i < r.length) (hj : j < y.length) :
      Across J x r y (setTag (some J) (r.drop i) ++ y.take (j+1))
  | both {i j : ℕ} (hi : i < x.length) (hj : j < y.length) :
      Across J x r y (joinedWord J (x.drop i) r ++ y.take (j+1))

theorem intact_of_across (h : ∀ z, Across J x r' y z → (model ht e p w).test z = 1) :
    intact ht e p w J x r' y := by
  let D := model ht e p w
  let X' := setTag (some J) x
  let R' := setTag (some J) r'
  have ha : weight D.test (joinedWord J x r') = weight D.test X' * weight D.test R' := by
    apply mass_join
    intro i hi j hj
    simp only [setTag_length] at hi hj
    rw [set_drop,(free_restriction ht e p w).prefix_end]
    exact h _ (.first hi hj)
  have hb : weight D.test (joinedWord J x r' ++ y) =
      weight D.test (joinedWord J x r') * weight D.test y := by
    apply mass_join
    intro i hi j hj
    rw [joined_length] at hi
    by_cases h₁ : i < x.length
    · rw [joinedWord,List.drop_append_of_le_length (by simp; omega),set_drop]
      exact h _ (.both h₁ hj)
    rw [joinedWord,List.drop_append,List.drop_eq_nil_of_le (by simp; omega),List.nil_append,
      setTag_length,set_drop]
    exact h _ (.last (by omega) hj)
  have he : weight D.test (joinedWord J x r' ++ y) =
      weight D.test x * weight D.test r' * weight D.test y := by
    rw [hb,ha]
    exact congrArg (· * weight D.test y)
      (congrArg₂ (· * ·) ((free_weight ht e p w).set x (some J)) ((free_weight ht e p w).set r' (some J)))
  exact he.ge.trans (weight_le_strict D.test_unit _)

theorem witness_of_broken (h : ¬ intact ht e p w J x r' y) :
    ∃ z, Across J x r' y z ∧ (model ht e p w).test z ≠ 1 := by
  by_contra! hn
  exact h (intact_of_across hn)

def earlyLoss (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) : Charge X p := fun _ x r y =>
  if ∃ z, Across J x r y z ∧ (model ht e p w).early z ≠ 1 then 1 else 0

theorem earlyLoss_nn (i : ℕ) (x r y : List (Letters X p)) :
    0 ≤ earlyLoss ht e p w J i x r y := by unfold earlyLoss; split <;> norm_num

end LinearCycles.Pieces
end
