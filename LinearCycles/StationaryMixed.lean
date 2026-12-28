module

public import LinearCycles.MixedMarks

/-! Simultaneously test a root, separated prescribed slots and an exponential of the soft overlap. The same random sublist is used in the root condition and the overlap. -/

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
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}
open Tests
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}
variable {offset : I → ℕ} {a₄ : I}
variable {qL qR : ℝ}
variable {θ : ℝ} {I' : Type} {U' : Finset I'} {z' : I' → V}
variable {Y : TransCut X p R c → Finset (Place p)}

omit [Fintype V] in
theorem root_mix (ht : VertexTransitive X) (e : V) (U : Finset I) (pos : I → ℕ)
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (D : ℕ) (v : V)
    (Y : TransCut X p R c → Finset (Place p)) (o : TransCut X p R c)
    (t x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    b * (withRoot ht e U pos slotNo label D v Y o * exp (t/2*x)) ≤
      b^2 * (if ∃ a ∈ Y o, stationSlots ht e o a = v then exp (t*x) else 0) +
      withRoot ht e U pos slotNo label D v Y o := by
  have h := withRoot_unit ht e U pos slotNo label D v Y o
  split
  · exact mark_mix h.1 h.2 hb
  next he =>
    have hn : ¬separatedRoot ht e U pos D v Y o := by
      rintro ⟨a,ha,hv,_⟩
      exact he ⟨a,ha,hv⟩
    simp [withRoot,hn]

theorem Selected.stationary_mixed (s : Selected ht e p α ε H C u L b₀ w R)
    (ht' : MomentRate α B ω u C t) (hv : LinearVisits (walkMetric ht e p w) U' z' B)
    (hc : c.left < R) (hr : 4*(p.radius+3)^2 ≤ R) (v : V) (hy : ∀ o, Y o ⊆ coreSlots p R 1 0)
    (slotNo : I → Fin (p.radius+3)) (label : I → V)
    (hd : shortEnd u+2 ≤ D) (hs : Apart U₀ pos D) (hp : ∀ a ∈ U₀, pos a < R)
    (hθ : 0 < θ) (hq : labelPrice p.radius α D ≤ θ^2) :
    Fintype.card V * (stationLaw ht e p R c w).mean (fun o =>
      withRoot ht e U₀ pos slotNo label D v Y o *
        exp (t/2 * overlapSum (walkMetric ht e p w) ω U' z' (Y o) (stationSlots ht e o))) ≤
      ((R:ℝ)^2 + rootCost p.radius R C)*θ^U₀.card := by
  let _ : Nonempty V := ⟨e⟩
  let P := stationLaw ht e p R c w
  let b := θ^U₀.card
  have hb : 0 < b := pow_pos hθ _
  have hm := (le_div_iff₀' (by positivity : 0 < (Fintype.card V:ℝ))).mp
    (s.stationary_moment ht' hv hc hr v Y hy)
  have hq' : labelPrice p.radius α D^U₀.card ≤ b^2 := by
    unfold b
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (labelPrice_pos _ _ _).le hq _
  have hh := (s.stationary_marks hc v hy slotNo label hd hs hp).trans
    (mul_le_mul_of_nonneg_left hq' (by unfold rootCost; positivity))
  apply le_of_mul_le_mul_left _ hb
  rw [mul_left_comm,← Law.scale]
  refine (mul_le_mul_of_nonneg_left (P.mono fun o =>
    root_mix ht e U₀ pos slotNo label D v Y o t _ hb.le) (Nat.cast_nonneg _)).trans ?_
  rw [Law.plus,Law.scale,mul_add,mul_left_comm (Fintype.card V:ℝ)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg b)) hh).trans_eq (by unfold b; ring)

end LinearCycles.Pieces
end
