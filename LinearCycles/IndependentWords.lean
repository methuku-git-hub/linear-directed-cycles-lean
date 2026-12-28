module

public import LinearCycles.Disclosure

/-! Expectations on independent words. A block can record its terminal tag
as well as the step. Internal tests ignore the last tag of their word. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} [Fintype A] (P : Law A) {k n : ℕ}

def raw (n : ℕ) := Law.independent (Ω := fun _ : Fin n => A) (fun _ => P)

def avg (n : ℕ) (f : List A → ℝ) := (raw P n).mean (fun x => f (List.ofFn x))

theorem avg_mono {f g : List A → ℝ} (h : ∀ x, x.length = n → f x ≤ g x) :
    avg P n f ≤ avg P n g :=
  (raw P n).mono fun _ => h _ List.length_ofFn

theorem avg_congr {f g : List A → ℝ} (h : ∀ x, x.length = n → f x = g x) :
    avg P n f = avg P n g :=
  (raw P n).congr fun _ _ => h _ List.length_ofFn

theorem avg_nonneg {f : List A → ℝ} (h : ∀ x, x.length = n → 0 ≤ f x) :
    0 ≤ avg P n f :=
  (raw P n).ge_zero fun _ => h _ List.length_ofFn

theorem avg_const (n : ℕ) (r : ℝ) : avg P n (fun _ => r) = r :=
  (raw P n).mean_const r

theorem avg_scale (n : ℕ) (r : ℝ) (f : List A → ℝ) :
    avg P n (fun x => r * f x) = r * avg P n f := (raw P n).scale _ _

theorem avg_scale_right (n : ℕ) (r : ℝ) (f : List A → ℝ) :
    avg P n (fun x => f x * r) = avg P n f * r := (raw P n).scale_right _ _

theorem avg_sub (n : ℕ) (f g : List A → ℝ) :
    avg P n (fun x => f x - g x) = avg P n f - avg P n g := (raw P n).minus _ _

theorem avg_sum {I : Type} (n : ℕ) (t : Finset I) (f : I → List A → ℝ) :
    avg P n (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, avg P n (f i) :=
  (raw P n).sum t (fun x i => f i (List.ofFn x))

theorem avg_append (k n : ℕ) (f : List A → ℝ) :
    avg P (k+n) f = avg P k (fun x => avg P n (fun y => f (x++y))) := by
  simp only [avg,Law.mean,raw,Law.independent,Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun x y =>
    (∏ i, P.mass (x i)) * ((∏ i, P.mass (y i)) * f (List.ofFn x ++ List.ofFn y)))]
  symm
  apply Fintype.sum_equiv (Fin.appendEquiv k n)
  rintro ⟨x,y⟩
  change _ = (∏ i, P.mass (Fin.append x y i)) * f (List.ofFn (Fin.append x y))
  rw [List.ofFn_fin_append,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,mul_assoc]

end LinearCycles.Intervals
end
