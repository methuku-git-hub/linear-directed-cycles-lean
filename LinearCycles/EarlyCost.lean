module

public import LinearCycles.GeometryCost

/-! Bound the non-information losses of the provisional step by separation
and spacing. Both estimates read only the previously constructed tests. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real Geometry
variable {X : Digraph V} {e : V} {I : Type} [Fintype I] {K : Kernel V}
  {F Y : I → List A → V} {β α ε : ℝ} {G H : ℕ} {B : Finset ℕ} {tag : A → ℕ}

def rate (α : ℝ) (G J : ℕ) (B : Finset ℕ) (tag : A → ℕ) (n : ℕ) :=
  tag_price B tag D.law n + geometryPrice α G J n

omit [Fintype V] in
theorem rate_nonneg (α : ℝ) (G J : ℕ) (B : Finset ℕ) (tag : A → ℕ) (n : ℕ) :
    0 ≤ D.rate α G J B tag n :=
  add_nonneg (tag_price_nonneg _ _ _ _) (geometry_nonneg _ _ _ _)

variable {D} (hl : D.Layout X e α β G K F Y)
    (hu : ∀ x, D.early x = spacing B tag x * gapTest K β G F Y x)
include hl hu

theorem Layout.single {x : List A} (hx : x.length = 1) : D.early x = 1 := by
  rw [hu,spacing_short _ _ (by omega),gapTest,ite_eq_right (by linarith [hl.threshold]),mul_one]

theorem Layout.early_cost (ht : VertexTransitive X) (hd : D.TagData α H B tag)
    (h₁ : ∀ x, x.length = 1 → D.test x = 1)
    (hb : D.Before ε n) (he : ε ≤ 1/2) :
    Paid D.law (D.omitLast n) (D.rate α G (Fintype.card I) B tag) n := by
  intro k hk hk'
  rw [D.omit_total hk',D.omit_total (by omega : n-k < n)]
  have hA := spacing_bound B tag D.law D.test_unit h₁ he (fun i hi => (hb i hi).2) hk hk'
  have hB := hl.cost ht hd hb he hk hk'
  let f (x : List A) := strict D.test x * (1 - spacing B tag x)
  let g (x : List A) := strict D.test x * (1 - gapTest K β G F Y x)
  have hx : Intervals.cost D.law (D.omitLast n) n ≤ avg D.law n f + avg D.law n g := by
    have ho : avg D.law n (fun x => f x + g x) = avg D.law n f + avg D.law n g :=
      (raw D.law n).plus (fun y => f (List.ofFn y)) (fun y => g (List.ofFn y))
    rw [← ho]
    apply avg_mono
    intro x hx
    rw [debt,D.omit_strict hx,omitLast,ite_eq_left hx,hu]
    unfold f g
    have h₀ := mul_nonneg (strict_mem D.test_unit x).1 (mul_nonneg
      (sub_nonneg.mpr (spacing_unit B tag x).2) (sub_nonneg.mpr (gap_unit K β G F Y x).2))
    linarith
  refine hx.trans ((add_le_add hA hB).trans_eq ?_)
  rw [rate,sigma,sigma,add_mul,add_mul]

theorem Layout.budget (ht : VertexTransitive X) (hd : D.TagData α H B tag)
    (h₁ : ∀ x, x.length = 1 → D.test x = 1)
    {N : ℕ} {t : ℕ → ℝ} (ht' : ∀ l, 0 ≤ t l)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (ha : 4 * ∑ l ∈ Icc 2 N, (l:ℝ)*(D.rate α G (Fintype.card I) B tag l + t l) ≤ ε) :
    D.Budget ε (D.rate α G (Fintype.card I) B tag) t N :=
  ⟨he',he,D.rate_nonneg _ _ _ _ _,ht',ha,fun _ => hl.single hu,
    fun _ _ _ hb => hl.early_cost hu ht hd h₁ hb he'⟩

end LinearCycles.Intervals.Model
end
