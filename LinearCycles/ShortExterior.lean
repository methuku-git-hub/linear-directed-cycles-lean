module

public import LinearCycles.CoreDimensions
public import LinearCycles.VisitBall

/-! A disjoint collection of positive classes with common exterior data and at most R to the power 1/10000 pieces outside the core. The cut is strictly inside the exposed stretches. -/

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
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {B v : ℕ}

def FitsCore (R : ℕ) (c : Window) (d : ℕ × ℕ) :=
  c.left + 1 ≤ d.1 ∧ c.right < d.2 ∧ d.1+d.2 < R ∧
    ((d.1+d.2:ℕ):ℝ) ≤ (R:ℝ)^((1:ℝ)/10000)

set_option exponentiation.threshold 512 in
theorem short_core {A : Finset (CutWord X p R (cutWindow B R))} (hb : 401*10000 ≤ B) (hw : Dimensions α ε C B R)
    (h : CoreClass ht e p R (cutWindow B R) w C (firstLength B R) d A) :
    FitsCore R (cutWindow B R) d := by
  let v := cutRoot B R
  have hv : 10000 ≤ v := le_trans (by norm_num) hw.large
  have he : v^B ≤ R := root_le (by omega)
  obtain ⟨hn,hh,h₁,h₂⟩ := first_fits hv hb he
  obtain ⟨hi,hj,hl⟩ := mem_zones.mp h.index
  change v^300 ≤ d.1 at hi
  change v^300 ≤ d.2 at hj
  change (powers v).left+1 ≤ d.1 ∧ (powers v).right < d.2 ∧ _ ∧ _
  refine ⟨Nat.le_trans h₁ hi,Nat.lt_of_lt_of_le h₂ hj,hl,?_⟩
  have ht : (v:ℝ) ≤ ((v^300:ℕ):ℝ) := by
    exact_mod_cast Nat.le_self_pow (by decide : 300 ≠ 0) v
  have hm : log (ratioLimit R C) ≤ ((v^300:ℕ):ℝ) :=
    hw.log_small.trans ((div_le_self (by positivity : 0 ≤ (v:ℝ)) (by norm_num)).trans ht)
  have hu := penalty_bound (by omega : 1 ≤ R) hn hm h.short
  refine outer_power (by omega) hb he (curved_to_power hv ?_) (curved_to_power hv ?_)
  · exact (le_add_of_nonneg_right (curved_nn _)).trans hu
  exact (le_add_of_nonneg_left (curved_nn _)).trans hu

theorem Selected.short_exteriors (s : Selected ht e p α ε H C u L b₀ w R)
    (hb : 401*10000 ≤ B) (hw : Dimensions α ε C B R) :
    ∃ S, CoreFamily ht e p R (cutWindow B R) w C (firstLength B R) S ∧
      ∀ z ∈ S, FitsCore R (cutWindow B R) z.1 := by
  have hv : 10000 ≤ cutRoot B R := le_trans (by norm_num) hw.large
  obtain ⟨hn,hh,_,_⟩ := first_fits hv hb (root_le (by omega : 0 < B) (R := R))
  have hl : (cutWindow B R).left < R := lt_trans (Nat.lt_succ_self _) hw.tail
  obtain ⟨S,hs⟩ := s.select_classes hl hn hh
  exact ⟨S,hs,fun z hz => short_core hb hw (hs.data z hz).2⟩

end LinearCycles.Pieces
end
