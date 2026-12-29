module

public import LinearCycles.Bands

/-! A local lemma on the positive support. Replacing coordinates of zero mass by fixed positive outcomes preserves every probability and every support inclusion. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable {I : Type} {V : Type} {S : Finset ι} {x y : ∀ i, Ω i}

theorem positive_atom {T : Type} [Fintype T] (p : Law T) : ∃ a, p.mass a ≠ 0 := by
  by_contra! h
  have hp := p.norm
  simp [h] at hp

def project (x : ∀ i, Ω i) (i : ι) : Ω i :=
  if (P i).mass (x i) ≠ 0 then x i else (positive_atom (P i)).choose

theorem project_mass (x : ∀ i, Ω i) : (independent P).mass (project P x) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  unfold project
  split
  · assumption
  exact (positive_atom (P i)).choose_spec

theorem project_fixed (h : (independent P).mass x ≠ 0) : project P x = x := by
  funext i
  exact ite_eq_left (fun he => h (prod_eq_zero (mem_univ i) he))

omit [Fintype ι] [DecidableEq ι] in
theorem project_agree (h : Agree S x y) : Agree S (project P x) (project P y) :=
  fun i hi => by simp only [project,h i hi]

def ReadsOn (S : Finset ι) (A : (∀ i, Ω i) → Prop) :=
  ∀ x y, (independent P).mass x ≠ 0 → (independent P).mass y ≠ 0 →
    Agree S x y → (A x ↔ A y)

theorem project_prob (A : (∀ i, Ω i) → Prop) :
    (independent P).prob (fun x => A (project P x)) = (independent P).prob A :=
  Law.congr _ fun x hx => by simp only [project_fixed P hx]

theorem supported_choice [Fintype I] (d : I → ℕ) (R : ℝ) (hr : 0 ≤ R)
    (A : I → (∀ i, Ω i) → Prop) (S : I → Finset ι)
    (hs : ∀ i, ReadsOn P (S i) (A i))
    (L : I → Finset V) (M : V → Finset I)
    (hn : ∀ i j, j ≠ i → (∀ v ∈ L i, j ∉ M v) → Disjoint (S i) (S j))
    (hd : ∀ i, 0 < d i) (hl : ∀ i, (L i).card ≤ d i)
    (hm : ∀ v n, (((M v).filter (fun i => d i = n)).card : ℝ) ≤ exp (R*n))
    (hp : ∀ i, (independent P).prob (A i) ≤ exp (-(R+5)*d i)) :
    ∃ x, (independent P).mass x ≠ 0 ∧ ∀ i, ¬A i x := by
  obtain ⟨x,hx⟩ := choice_by_size d P R hr (fun i x => A i (project P x)) S
    (fun i x y h => hs i _ _ (project_mass P x) (project_mass P y) (project_agree P h))
    L M hn hd hl hm (fun i => (project_prob P (A i)).trans_le (hp i))
  exact ⟨project P x,project_mass P x,hx⟩

end LinearCycles.Law
end
