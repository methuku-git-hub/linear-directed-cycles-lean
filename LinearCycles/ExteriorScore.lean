module

public import LinearCycles.OutsidePrice

/-! The score at a terminal word restricts the possible hidden tag sums and weights each exterior by the provisional probability of its final vertex. -/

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
variable {z₀ : Word X p R}
variable (s : Selected ht e p α ε H C u L b₀ w R)

def Selected.finalLaw : Law V :=
  let D := model ht e p w
  Info.push (D.prior s.advance.2.1) (fun x => D.last (List.ofFn x))

include s

theorem Selected.final_price (hz : ((model ht e p w).terminalLaw R).mass z₀ ≠ 0) :
    let D := model ht e p w
    let l := List.ofFn z₀
    D.tax l ≤ 2*(R:ℝ)+1 ∧
      D.tax l ≤ log (s.finalLaw.mass (endpoint ht e l)) + p.score R + 1 ∧
      0 < s.finalLaw.mass (endpoint ht e l) := by
  let D := model ht e p w
  let v := D.last (List.ofFn z₀)
  have hp := s.advance.2.1
  have hr := D.terminal_failed s.pos hp s.debit_pos z₀
  have he := left_ne_zero_of_mul (div_ne_zero_iff.mp (hr.symm.trans_ne hz)).1
  have hu : 0 < s.finalLaw.mass v := (s.finalLaw.nonneg v).lt_of_ne
    (Info.has_mass (D.prior hp) (fun u => D.last (List.ofFn u)) z₀ he).symm
  have hv : s.finalLaw.mass v ≤ 1 :=
    (single_le_sum (f := s.finalLaw.mass) (fun _ _ => s.finalLaw.nonneg _) (mem_univ v)).trans_eq
      s.finalLaw.norm
  have hh : -log (s.finalLaw.mass v) + D.tax (List.ofFn z₀) < p.score R + 1 := by
    rw [show s.finalLaw.mass v = D.observed D.test R v from D.observed_eq hp v]
    exact D.terminal_score s.pos hp s.debit_pos hz
  exact ⟨by linarith [log_nonpos hu.le hv,s.plan.bounds.upper R],by
    change D.tax _ ≤ log (s.finalLaw.mass v) + _ + _
    linarith,hu⟩

theorem Selected.outside_score (hz : ((model ht e p w).terminalLaw R).mass z₀ ≠ 0)
    (h : i+k+j = R) (hE : exterior ht e i j (List.ofFn z₀) = E) :
    E.cost < 2*R+2 ∧
      exp ((E.cost:ℝ) - p.score k) ≤
        s.finalLaw.mass (E.target ht e) * exp (2*((i:ℝ)+j)+1) := by
  let D := model ht e p w
  let l := List.ofFn z₀
  have hl : i+j ≤ l.length := by simp only [l,List.length_ofFn]; omega
  have hc : (E.cost:ℝ) ≤ D.tax l := by
    rw [← hE]
    change (insideCost (part l i (l.length-j)):ℝ) ≤ _
    rw [inside_eq ht e w]
    exact smaller_tax (mark (p := p)) l (by omega) (by omega)
  have ht₀ : E.target ht e = endpoint ht e l := by rw [← hE]; exact outside_target ht e hl
  obtain ⟨hf,hh,hp⟩ := s.final_price hz
  refine ⟨Nat.lt_succ_of_le ?_,?_⟩
  · exact_mod_cast hc.trans hf
  rw [ht₀,← le_log_iff_exp_le (mul_pos hp (exp_pos _)),log_mul hp.ne' (exp_pos _).ne',log_exp]
  have hs : p.score R - p.score k ≤ 2*((i:ℝ)+j) := by
    rw [s.plan.score_eq,← Nat.cast_add,show i+j = R-k by omega]
    exact score_diff s.plan.wide.upper (by omega)
  change D.tax l ≤ log (s.finalLaw.mass (endpoint ht e l)) + p.score R + 1 at hh
  linarith

end LinearCycles.Pieces
end
