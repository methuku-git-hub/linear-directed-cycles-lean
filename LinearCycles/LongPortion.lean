module

public import LinearCycles.LocalEnds
public import LinearCycles.CrossParts

/-! For a portion carrying at least a third of a long crossing, dropping the two outside letters still leaves a long interval. The atom bound pays for a ball at the scale of the whole crossing. -/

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

theorem Wide.third (h : Wide α ε u) (hn : gapStart u ≤ n) (hl : n ≤ 3*l) :
    2 < l ∧ n ≤ 4*(l-2) ∧ Long α (l-2) := by
  have ha := h.alpha
  obtain ⟨hs,hb⟩ := h.log_big
  have hh : 24 ≤ gapStart u := by
    exact_mod_cast (show (24:ℝ) ≤ gapStart u by linarith [h.gap.1])
  have hd : n ≤ 4*(l-2) := by omega
  have ht := h.gap.1.trans (by exact_mod_cast hn.trans hd : (gapStart u:ℝ) ≤ 4*((l-2:ℕ):ℝ))
  exact ⟨by omega,hd,by exact_mod_cast (show (20:ℝ) ≤ ((l-2:ℕ):ℝ) by linarith),
    by linarith [h.large,mul_le_mul_of_nonneg_left ht (sq_nonneg α)],
    by linarith [mul_le_mul_of_nonneg_left ht ha.le]⟩

theorem portion_decay (ha : 0 < α) (hp : p.beta ≤ α/2000) (hn : n ≤ 4*m) :
    exp (-(α*m)/100)*(2*exp (2*p.beta*n))*4 ≤ 8*exp (-(α*n)/1000) := by
  have hh : (n:ℝ) ≤ 4*m := by exact_mod_cast hn
  rw [show exp (-(α*m)/100)*(2*exp (2*p.beta*n))*4 =
    8*(exp (-(α*m)/100)*exp (2*p.beta*n)) by ring,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh ha.le,mul_le_mul_of_nonneg_right hp
    (Nat.cast_nonneg (α := ℝ) n),show 0 ≤ α*n by positivity]

theorem Selected.portion_bound (s : Selected ht e p α ε H C u L b w R)
    (hn : p.cutoff ≤ n) (hl : n ≤ 3*l) (hl' : l < R)
    (hy : (model ht e p w).LastSlot X e Y₀)
    (hs : ∀ x y : List (Letters X p), 0 < x.length → S₀ (x++y) = S₀ x)
    (hv : ∀ x, ((S₀ x).card:ℝ) ≤ 2*exp (2*p.beta*n)) :
    (model ht e p w).keptAvg l (fun x => if Y₀ x ∈ S₀ x then 1 else 0) ≤
      8*exp (-(α*n)/1000) := by
  let D := model ht e p w
  have hh := s.plan.bounds
  obtain ⟨h₁,h₂,h₃⟩ := s.plan.wide.third (s.plan.cutoff.ge.trans hn) hl
  have hb : D.Before ε l := fun i hi => s.advance.1 i (hi.trans hl')
  have hf := framed ht e p w
  have hu := Intervals.Model.atom hf ht (tag_data ht e w hh) h₃
    (fun i hi => hb i (by omega)) hh.small
  have ht' : 1+(l-2)+1 = l := by omega
  have hz := gap_bound hf ht ht' (by decide) (by omega) (by decide) hy S₀ hs hv (exp_pos _).le hu
  obtain ⟨hp,hj⟩ := s.advance.1 _ hl'
  have he := D.compare_split ht' (by decide) (by decide) (Or.inl rfl) hb hh.small
  have hw := isolate D.law D.test_unit hh.small hj (by omega : 1 ≤ l)
  have he' : D.sigma 1 * D.sigma (l-2) * D.sigma 1 ≤ 4*D.sigma l := by
    change D.sigma 1 * D.sigma (l-1) ≤ 2*D.sigma l at hw
    linarith only [he,hw]
  rw [keptAvg,div_le_iff₀ hp]
  refine le_trans ?_ (hz.trans ((mul_le_mul_of_nonneg_left he' (by positivity)).trans ?_))
  · apply avg_mono
    intro x hx
    unfold meets
    split
    · rw [mul_one]
      exact weight_le_strict D.test_unit _
    simp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (portion_decay hh.alpha hh.narrow h₂) hp.le

end LinearCycles.Pieces
end
