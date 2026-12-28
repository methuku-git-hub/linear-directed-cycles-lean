module

public import LinearCycles.CutExterior
public import LinearCycles.InitialPrice
public import LinearCycles.ExteriorPenalty

/-! Charge for the possible cut labels once in the initial budget. On a single class the label is already fixed. -/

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

local instance (priority := high) {n : ℕ} : DecidableEq (Fin n × Outside X p) :=
  fun _ _ => Classical.propDecidable _

def exteriorBudget (R n : ℕ) := (R:ℝ) * ((2*(R:ℝ)+2)*exp (4*(n:ℝ)+1))
def zones (R n : ℕ) :=
  ((Finset.range R) ×ˢ (Finset.range R)).filter fun d => n ≤ d.1 ∧ n ≤ d.2 ∧ d.1+d.2 < R

theorem mem_zones : d ∈ zones R n ↔ n ≤ d.1 ∧ n ≤ d.2 ∧ d.1+d.2 < R := by
  simp only [zones,mem_filter,mem_product,mem_range]
  omega

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.exterior_budget (hc : c.left < R) (hn : n+n < R) :
    let U := cutSupport ht e p R c w
    let S := U.image (cutExterior ht e p R c (n,n))
    ∑ E ∈ S, cutPrice ht e p R c w (n,n) E ≤ exteriorBudget R n := by
  let U := cutSupport ht e p R c w
  let S := U.image (cutExterior ht e p R c (n,n))
  let B := S.image Prod.snd
  let k := R-(n+n)
  have hh := s.initial_price (by unfold k; omega : 0 < k) (by unfold k; omega : n+k+n = R)
    B (by
      intro E hE
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hE
      obtain ⟨o,ho,rfl⟩ := mem_image.mp hz
      exact ⟨o.2,cutSupport_word ho,rfl⟩)
  rw [show 2*((n:ℝ)+n)+1 = 4*(n:ℝ)+1 by ring] at hh
  refine (sum_box (univ : Finset (Fin (c.left+1))) B Prod.fst Prod.snd
    (fun _ E => E.price ht e w k) (fun _ _ E _ => E.price_nn ht e w k)
    (fun _ _ _ _ => Prod.ext) (fun _ h => ⟨mem_univ _,mem_image_of_mem _ h,le_rfl⟩)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,exteriorBudget]
  have he : ((c.left+1:ℕ):ℝ) ≤ R := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

theorem Selected.exterior_upper (hd : 0 < d.1) (hl : d.1+d.2 < R)
    (hE : Z ∈ (cutSupport ht e p R c w).image (cutExterior ht e p R c d)) :
    Extraction.mass (cutLaw ht e p R c w).mass
      (fiber (cutSupport ht e p R c w) (cutExterior ht e p R c) d Z) ≤
        16*(R:ℝ)^C * cutPrice ht e p R c w d Z := by
  obtain ⟨o,_,rfl⟩ := mem_image.mp hE
  have hb := outside_lengths ht e (x := List.ofFn o.2) (i := d.1) (j := d.2)
    (by simpa using hl.le)
  refine (cutExterior_le ht e w (fun _ h => (mem_filter.mp h).2)).trans ?_
  exact s.outside_price (by omega : d.1+(R-(d.1+d.2))+d.2 = R) hd (by omega) hb.1 hb.2

theorem Selected.exterior_scheme (hc : c.left < R) (hn : 0 < n) (hu : n+n < R) :
    Scheme (cutLaw ht e p R c w).mass (cutSupport ht e p R c w) (cutExterior ht e p R c)
      (cutPrice ht e p R c w) (zones R n) (n,n) (exteriorBudget R n) (16*(R:ℝ)^C) := by
  have hp := s.pos
  refine ⟨fun _ h => cutSupport_pos h,mem_zones.mpr ⟨le_rfl,le_rfl,hu⟩,
    by unfold exteriorBudget; positivity,by positivity,?_,s.exterior_budget hc hu⟩
  intro d hd E hE
  obtain ⟨h₁,_,h₂⟩ := mem_zones.mp hd
  exact s.exterior_upper (hn.trans_le h₁) h₂ hE

end LinearCycles.Pieces
end
