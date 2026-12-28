module

public import LinearCycles.FarSites

/-! Every nonbulk site belongs to an end ball. The neighborhood of the nonbulk set therefore meets an admissible list at few slots, even with repetitions. -/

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
variable {D₂ : ℕ} {a₁ : Place p}
open Filter

def TwoBalls (W : Kernel V) (S : Finset V) (t : ℝ) :=
  ∃ x y : V, S ⊆ near W x t ∪ near W y t

theorem TwoBalls.mono {S' : Finset V} (h : TwoBalls W S t) (hs : S' ⊆ S) : TwoBalls W S' t := by
  obtain ⟨x,y,hxy⟩ := h
  exact ⟨x,y,hs.trans hxy⟩

theorem CoreClass.nonbulk_balls (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (hs : FitsCore R c (i,j))
    (hf : FarBound p.radius D₂ N) (hk : Sites.Scale (p.radius+3) D₂ N)
    (hr : R ≤ N) (g : Aut X) :
    TwoBalls (walkMetric ht e p w) ((h.sites N g).likely (Sites.cutoff N D₂)) (deepWidth N) := by
  have hn : A.Nonempty := by
    by_contra! he
    have := h.pos
    simp [he,Extraction.mass] at this
  obtain ⟨o,ho⟩ := hn
  refine ⟨g • position ht e i (List.ofFn o.2),g • position ht e (R-j) (List.ofFn o.2),?_⟩
  intro v hv
  by_contra he
  simp only [mem_union,near,mem_filter,mem_univ,true_and,not_or,not_le] at he
  let F := h.sites N g
  have hu : F.site v ≤ Sites.cutoff N D₂ / 2 := by
    refine (F.site_le v).trans ((sum_le_sum fun a ha =>
      h.far_slot s hs ho hf he.1.le he.2.le ha).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact hk.thin (h.prepared s hk hr g).count
  have hp : 0 < Sites.cutoff N D₂ := by have := hk.pos; unfold Sites.cutoff; positivity
  linarith only [hp,hu,F.mem_likely.mp hv]

theorem TwoBalls.nearby (h : TwoBalls W S t) (hw : Light W)
    (hv : LinearVisits W U₀ z₁ B) (hh : 1 ≤ t+σ) :
    ((U₀.filter (fun a => ∃ v ∈ S, z₁ a ∈ near W v σ)).card:ℝ) ≤ 2*B*(t+σ) := by
  obtain ⟨x,y,hs⟩ := h
  let F := fun b => U₀.filter fun a => z₁ a ∈ near W b (t+σ)
  have he : U₀.filter (fun a => ∃ v ∈ S, z₁ a ∈ near W v σ) ⊆ F x ∪ F y := by
    intro a ha
    obtain ⟨ha,v,hv,hz⟩ := mem_filter.mp ha
    have hb (b) (hb : v ∈ near W b t) : a ∈ F b := by
      refine mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [neg_add,exp_add]
      exact (mul_le_mul (mem_filter.mp hb).2 (mem_filter.mp hz).2 (exp_pos _).le
        (hw.positive _ _)).trans (hw.triangle _ _ _)
    exact mem_union.mpr ((mem_union.mp (hs hv)).imp (hb x) (hb y))
  have hh' := (card_le_card he).trans (card_union_le _ _)
  have hc := Nat.cast_le (α := ℝ) |>.mpr hh'
  rw [Nat.cast_add] at hc
  exact hc.trans ((add_le_add (hv x _ hh) (hv y _ hh)).trans_eq (by ring))

end LinearCycles.Pieces
end
