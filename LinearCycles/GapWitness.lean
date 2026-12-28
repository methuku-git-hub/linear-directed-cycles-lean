module

public import LinearCycles.CrossLayouts
public import LinearCycles.JoinSpacing

/-! A geometric loss does not see the two changes of tag. Match each witness to one of the layouts, including the empty middle walk. -/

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
variable {Y : List (Letters X p) → ℕ → ℝ} {N : ℕ}
variable {F : List (Letters X p) → ℝ} {g : Aut X} {a₀ : ℕ} {η : ℝ}
variable {j₀ : Fin (a.right+1)} {Z₀ : CutWord X p R a}
variable {P : Law T} {G : T → List (Letters X p)} {D : Model (Letters X p) V}
variable {side : Bool}
variable {J : p.sizes} {y z' r' : List (Letters X p)} {m₀ : ℕ}
variable {j₁ : Fin ((cutWindow B R).right+1)}
open Geometry
variable {Y₀ : List (Letters X p) → V} {S₀ : List (Letters X p) → Finset V}
variable {i₀ : Pair p.radius}
variable {A : Type} [Fintype A] {Q : Law A} {G' : A → List (Letters X p)}
variable {l₁ l₂ l₃ : ℕ}
variable {v₁ : Bool × ℕ × ℕ × ℕ}

theorem close_join (hx : 0 < x.length) (hy : 0 < y.length) (r : List (Letters X p))
    (J : p.sizes) (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (n : ℕ) :
    closeWord ht e p w n (joinedWord J x r ++ y) = closeWord ht e p w n (x++r++y) := by
  have he (i : Pair p.radius) :
      first e p.radius i (joinedWord J x r ++ y) = first e p.radius i (x++r++y) := by
    rw [first,joinedWord,List.append_assoc,List.append_assoc,
      initial_append _ _ _ (by simpa using hx : 0 < (setTag (some J) x).length),
      (free_initial _ _ _).set,initial_append _ _ _ hx]
  have hf (i : Pair p.radius) :
      last ht e p.radius i (joinedWord J x r ++ y) = last ht e p.radius i (x++r++y) := by
    rw [last,final_append _ _ _ _ _ hy,join_frame,final_append _ _ _ _ _ hy]
  simp only [closeWord,vicinity,hf,he]
  rfl

theorem close_single (hx : 0 < x.length) (hy : 0 < y.length)
    (J : p.sizes) (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (n : ℕ) :
    closeWord ht e p w n (setTag (some J) x ++ y) = closeWord ht e p w n (x++y) := by
  simpa [joinedWord,setTag] using close_join hx hy [] J ht e w n

theorem geometry_join (hx : x.length < R) (hr : r'.length < R) (hy : y.length < R)
    (hz : Across J x r' y z') (hn : p.cutoff ≤ z'.length)
    (hc : closeWord ht e p w z'.length z' = 1) :
    1 ≤ geometryLoss ht e p w R x r' y := by
  cases hz with
  | @first i j hi hj =>
    rw [close_single (by simp; omega) (by simp; omega)] at hc
    refine geometry_charge (side := true) hx hr hy (Nat.sub_le x.length i)
      (show j+1 ≤ r'.length by omega) (Nat.zero_le _) hn (by simp; omega) ?_
    simpa only [portion,Bool.false_eq_true,ite_false,ite_true,Nat.sub_sub_self hi.le,
      List.take_zero,List.append_nil] using hc
  | @last i j hi hj =>
    rw [close_single (by simp; omega) (by simp; omega)] at hc
    refine geometry_charge (side := false) hx hr hy (Nat.zero_le _) (Nat.sub_le r'.length i)
      (show j+1 ≤ y.length by omega) hn (by simp; omega) ?_
    simpa only [portion,Bool.false_eq_true,ite_false,ite_true,Nat.sub_sub_self hi.le,
      Nat.sub_zero,List.drop_length,List.nil_append] using hc
  | @both i j hi hj =>
    rw [close_join (by simp; omega) (by simp; omega)] at hc
    refine geometry_charge (side := true) hx hr hy (Nat.sub_le x.length i)
      (le_refl _) (show j+1 ≤ y.length by omega) hn (by simp; omega) ?_
    simpa only [portion,Bool.false_eq_true,ite_false,ite_true,Nat.sub_sub_self hi.le,
      List.take_length] using hc

theorem Selected.early_charge (s : Selected ht e p α ε H C u L b w R)
    (hx : x.length < R) (hr : r'.length < R) (hy : y.length < R) (J : p.sizes) (i : ℕ) :
    earlyLoss ht e p w J i x r' y ≤ spacingLoss R x r' y + geometryLoss ht e p w R x r' y := by
  have hp := s.plan.bounds
  have h₁ := spacingLoss_nn R x r' y
  have h₂ := geometryLoss_nn ht e p w R x r' y
  unfold earlyLoss
  split
  next h =>
    obtain ⟨z,hz,hv⟩ := h
    by_cases ht' : Violation p.sizes (mark (p := p)) z
    · exact (spacing_join hx hr hy hz ht').trans (le_add_of_nonneg_right h₂)
    simp only [model,spacing,ite_eq_right ht',one_mul] at hv
    obtain ⟨hn,hh⟩ := gap_loss hp.beta (by have := hp.geo; omega) hv
    refine le_trans (geometry_join hx hr hy hz hn ?_) (le_add_of_nonneg_left h₁)
    exact ite_eq_left hh
  exact add_nonneg h₁ h₂

end LinearCycles.Pieces
end
