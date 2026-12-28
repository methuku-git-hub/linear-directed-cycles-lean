module

public import LinearCycles.SuffixLaw

/-! An endpoint atom bound on every sufficiently long interval used
before stopping. The provisional endpoint estimate permits stopping at that length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}
open Real
variable {X : Digraph V} {e : V} {ε α : ℝ} {H : ℕ} {tag : A → ℕ} {B : Finset ℕ}

structure TagData (D : Model A V) (α : ℝ) (H : ℕ) (B : Finset ℕ) (tag : A → ℕ) : Prop where
  safe : ∀ x, D.early x ≠ 0 → spacing B tag x ≠ 0
  tags : ∀ a, tag a = 0 ∨ tag a ∈ B
  powers : Lacunary B
  pos : 0 < H
  minimum : ∀ i ∈ B, H ≤ i
  tax : D.tax = taxSum tag
  alpha : 0 < α
  threshold : 400 ≤ α*(H:ℝ)^9
  lower : ∀ k : ℕ, α*k ≤ D.score k

structure Long (α : ℝ) (n : ℕ) : Prop where
  many : 20 ≤ n
  size : 10000 ≤ α^2*n
  length : 500 ≤ α*n

variable {D} (hf : D.Framed X e) (ht : VertexTransitive X) (hd : D.TagData α H B tag)
include hf ht hd

theorem prior_atom (hl : Long α n) (hb : D.Before ε n)
    (he : ε ≤ 1/2) (hp : 0 < D.provisional n)
    (hj : ∀ l, 0 < l → l < n → (1-ε)*D.sigma l * D.sigma (n-l) ≤ D.provisional n)
    (v : V) : 2 * D.observed D.test n v ≤ exp (-(α*n)/100) :=
  D.three_endpoints hb he hp hj (fun r _ => hf.suffix ht r)
    hd.safe hd.tags hd.powers hd.pos hd.minimum hd.tax hd.alpha hl.size hd.threshold
    hl.many hl.length (hd.lower _) v

theorem atom (hl : Long α n) (hb : D.Before ε (n+1)) (he : ε ≤ 1/2) (v : V) :
    D.entry n v ≤ exp (-(α*n)/100) * D.sigma n := by
  have hn := hl.many
  obtain ⟨hp,hj⟩ := hb n (by omega)
  have hu : D.sigma n ≤ D.provisional n := avg_mono D.law fun x hx => D.pre_upper (by omega)
  have hv : D.provisional n ≤ 2 * D.sigma n :=
    (D.prior_upper (by decide : 0 < 1) (by omega : 1 < n)).trans
      (isolate D.law D.test_unit he hj (by omega : 1 ≤ n))
  have hx := prior_atom hf ht hd hl (fun i hi => hb i (by omega)) he (hp.trans_le hu)
    (fun i _ hi => (hj i hi.le).trans hu) v
  have hd' : D.observed D.test n v ≤ exp (-(α*n)/100)/2 := by linarith
  have h₁ := (div_le_iff₀ (hp.trans_le hu)).mp hd'
  refine le_trans ?_ (h₁.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)))
  apply avg_mono
  intro x hx
  rw [atEnd]
  split
  · exact D.pre_upper (by omega)
  exact le_rfl

end LinearCycles.Intervals.Model
end
