module

public import LinearCycles.SoftAverage

/-! Identify core counts with sums on the original slot indices. Translating the walk is equivalent to translating the comparison list in the opposite direction. -/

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
variable {I' Ω : Type} {U₁ : Finset I'} {z₂ : I' → V}

abbrev Place (p : Plan) := ℕ × Fin (p.radius+3)
def coreSlots (p : Plan) (R i j : ℕ) : Finset (Place p) := Ico i (R-j) ×ˢ univ

def slotMap (ht : VertexTransitive X) (e : V) (p : Plan) (g : Aut X)
    (x : List (Letters X p)) (a : Place p) := recording ht e p g x a.1 a.2

def coreMap (ht : VertexTransitive X) (e : V) (g : Aut X) (o : CutWord X p R c) :=
  slotMap ht e p g (List.ofFn o.2)

omit [Fintype V] in
theorem core_sum (ht : VertexTransitive X) (e : V) (i j : ℕ) (f : V → ℝ) (o : CutWord X p R c) :
    ∑ a ∈ coreSlots p R i j, f (coreMap ht e 1 o a) =
      coreCount ht e i j f true (R-(i+j)) o := by
  rw [coreSlots,sum_product,sum_Ico_eq_sum_range,show R-j-i = R-(i+j) by omega]
  unfold coreCount coreHits Encounters.total
  refine sum_congr rfl fun k hk => sum_congr rfl fun a _ => ?_
  have := mem_range.mp hk
  simp only [coreMap,slotMap,recording,one_smul,readIndex,ite_true,Nat.add_sub_cancel]
  rw [visit_subword ht e (by omega : i ≤ i+k) (by omega : i+k < R-j)
    (by rw [List.length_ofFn]; omega),Nat.add_sub_cancel_left]

theorem walk_translate (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (g : Aut X) (x y : V) :
    best (walkMetric ht e p w) (g • x) (g • y) = best (walkMetric ht e p w) x y :=
  metric_inv ht e p.radius p.horizon p.tags w (⟨g.val,g.property⟩ : Automorphism X) x y

theorem walk_pull (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (g : Aut X) (x y : V) :
    best (walkMetric ht e p w) (g⁻¹ • x) y = best (walkMetric ht e p w) x (g • y) := by
  rw [← walk_translate ht e p w g (g⁻¹ • x) y,smul_inv_smul]

theorem LinearVisits.translated (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B) (g : Aut X) :
    LinearVisits (walkMetric ht e p w) U₀ (fun a => g⁻¹ • z₁ a) B := by
  intro v t ht'
  have he (a : I) : g⁻¹ • z₁ a ∈ near (walkMetric ht e p w) v t ↔
      z₁ a ∈ near (walkMetric ht e p w) (g • v) t := by
    simp only [near,mem_filter,mem_univ,true_and]
    rw [← walk_translate ht e p w g v,smul_inv_smul]
  simp only [he]
  exact hv _ _ ht'

theorem overlap_translate (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (g : Aut X) (ω : ℝ) (U₀ : Finset I) (z₁ : I → V) (S : Finset (Place p))
    (x : List (Letters X p)) :
    overlapSum (walkMetric ht e p w) ω U₀ z₁ S (slotMap ht e p g x) =
      overlapSum (walkMetric ht e p w) ω U₀ (fun a => g⁻¹ • z₁ a) S (slotMap ht e p 1 x) := by
  simp only [overlapSum,softHits,affinity,slotMap,recording,one_smul,walk_pull]
  rfl

theorem Selected.slot_list (s : Selected ht e p α ε H C u L b₀ w R)
    {y : Fin R → Letters X p} (hy : ((model ht e p w).terminalLaw R).mass y ≠ 0)
    (g : Aut X) (i j : ℕ) :
    LinearVisits (walkMetric ht e p w) (coreSlots p R i j) (slotMap ht e p g (List.ofFn y))
      (((p.cutoff:ℝ)+2/p.beta)*((p.radius+3:ℕ):ℝ)) := by
  intro v t ht'
  refine s.ball_visits (v := v) hy g ht' _ fun a ha => ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp ha
  exact ⟨lt_of_lt_of_le (mem_Ico.mp (mem_product.mp hu).1).2 (Nat.sub_le _ _),hv⟩

end LinearCycles.Pieces
end
