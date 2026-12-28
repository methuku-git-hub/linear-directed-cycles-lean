module

public import LinearCycles.BothCharge

/-! Every list hit on a broken join is accounted for by an early restriction or by the information charge. No independence or positive-mass condition enters the pointwise inequality. -/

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

theorem Selected.info_paid (s : Selected ht e p α ε H C u L b w R)
    (ha : Across J x r' y z') (hf : OnlyInfo (model ht e p w) z')
    (g : Aut X) (U : V → Finset V) (i₀ : ℕ) :
    hitList ht e g U x (r'++y) ≤ infoSum ht e p w J U g i₀ x r' y := by
  let c := seamSaving J.val r'.length
  have hc : 0 ≤ c := (exp_pos _).le
  have h₁ := mul_nonneg hc (sideSum_nn (ht := ht) (e := e) (w := w) true x r')
  have h₂ := mul_nonneg hc (sideSum_nn (ht := ht) (e := e) (w := w) false r' y)
  have h₃ := mul_nonneg hc (bothSum_nn (ht := ht) (e := e) (w := w) (U := U) (g := g) x r' y)
  have hu := hit_le_one ht e g U x (r'++y)
  simp only [infoSum,mul_add]
  cases ha with
  | @first i j hi hj =>
    have hh := s.side_witness (by rw [List.length_drop]; omega : 0 < (x.drop i).length)
      (by rw [List.length_take]; omega : 0 < (r'.take (j+1)).length) true
      (m := r'.length) (by simp) hf
    have he := (hu.trans hh).trans (mul_le_mul_of_nonneg_left (side_le hi hj true) hc)
    exact he.trans ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))
  | @last i j hi hj =>
    have hh := s.side_witness (by rw [List.length_drop]; omega : 0 < (r'.drop i).length)
      (by rw [List.length_take]; omega : 0 < (y.take (j+1)).length) false
      (m := r'.length) (by simp) hf
    have he := (hu.trans hh).trans (mul_le_mul_of_nonneg_left (side_le hi hj false) hc)
    exact he.trans ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃))
  | both hi hj =>
    exact (both_paid s hi hj hf g U).trans (le_add_of_nonneg_left (add_nonneg h₁ h₂))

theorem Selected.broken_cover (s : Selected ht e p α ε H C u L b w R)
    (J : p.sizes) (U : V → Finset V) (t : ℕ) :
    BrokenCover ht e p w J U t (earlyLoss ht e p w J) (infoSum ht e p w J U) := by
  intro g i x r y _ _ _ h
  obtain ⟨z,hz,he⟩ := witness_of_broken h
  by_cases ht' : (model ht e p w).early z = 1
  · exact (s.info_paid hz ⟨ht',he⟩ g U i).trans (le_add_of_nonneg_left (earlyLoss_nn _ _ _ _))
  have hh : earlyLoss ht e p w J i x r y = 1 := by
    unfold earlyLoss
    exact ite_eq_left ⟨z,hz,ht'⟩
  rw [hh]
  exact (hit_le_one _ _ _ _ _ _).trans (le_add_of_nonneg_right (infoSum_nn _ _ _ _ _))

end LinearCycles.Pieces
end
