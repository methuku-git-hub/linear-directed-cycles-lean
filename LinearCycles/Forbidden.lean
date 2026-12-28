module

public import LinearCycles.Patterns

/-! A quantitative matching lemma with single forbidden cells and
pairs of forbidden simultaneous assignments. A cell is (arrival, exit). -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type}

abbrev Cell (E : Type) := E × E
variable (A : Finset (Cell E)) (B : Finset (Cell E × Cell E))

def prescriptions : (↥A ⊕ ↥B) → Finset (Cell E)
  | .inl a => {a.val}
  | .inr b => {b.val.1,b.val.2}

def weights (t : ℕ) : (↥A ⊕ ↥B) → ℝ
  | .inl _ => 1/t
  | .inr _ => 1/(t:ℝ)^2

def singles (p : Cell E) := A.filter (touches p)
def doubles (p : Cell E) := B.filter fun b => touches p b.1 ∨ touches p b.2

theorem tally {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] (c : ℝ) :
    (∑ a : S, if P a.val then c else 0) = (S.filter P).card * c := by
  have h : (univ : Finset ↥S) = S.attach := by ext; simp
  rw [h,sum_attach S (fun a => if P a then c else 0),← sum_filter,sum_const,nsmul_eq_mul]

theorem weighted_count (p : Cell E) (t : ℕ) :
    (∑ j ∈ around (prescriptions A B) p, weights A B t j) =
      (singles A p).card * (1/(t:ℝ)) + (doubles B p).card * (1/(t:ℝ)^2) := by
  rw [around,sum_filter,Fintype.sum_sum_type]
  simp only [prescriptions,weights,exists_mem_insert,mem_singleton,exists_eq_left]
  exact congrArg₂ (· + ·) (tally A (touches p) _)
    (tally B (fun b => touches p b.1 ∨ touches p b.2) _)

theorem bounded_load (p : Cell E) (t : ℕ) (ht : 4 ≤ t)
    (ha : 16 * (singles A p).card ≤ t) (hb : 16 * (doubles B p).card ≤ t^2) :
    (∑ j ∈ around (prescriptions A B) p, weights A B t j) ≤ 1/8 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [weighted_count,← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
  have h₁ : ((singles A p).card : ℝ)/t ≤ 1/16 := by
    rw [div_le_div_iff₀ ht' (by norm_num),one_mul,mul_comm]; exact_mod_cast ha
  have h₂ : ((doubles B p).card : ℝ)/(t:ℝ)^2 ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]; exact_mod_cast hb
  linarith

theorem avoid_pairs [Fintype E] {V : Type} (src dst : E → V)
    (π : Perm E) (hπ : ∀ i, src (π i) = dst i)
    (t : ℕ) (ht : 4 ≤ t) (hm : ∀ j, t+1 ≤ (exits src (src j)).card)
    (hd : ∀ b ∈ B, b.1 ≠ b.2)
    (ha : ∀ p, 16 * (singles A p).card ≤ t)
    (hb : ∀ p, 16 * (doubles B p).card ≤ t^2) :
    ∃ σ : Perm E, (∀ i, src (σ i) = dst i) ∧ (∀ i, (i,σ i) ∉ A) ∧
      ∀ i k, ((i,σ i),(k,σ k)) ∉ B := by
  let P := prescriptions A B
  let w := weights A B t
  have hc (j : ↥A ⊕ ↥B) : (P j).card ≤ 2 := by
    cases j with
    | inl a => simp [P,prescriptions]
    | inr b => simp [P,prescriptions,hd _ b.property]
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hw (j) : 0 ≤ w j := by cases j <;> simp only [w,weights] <;> positivity
  have hu (j) : w j ≤ 1/4 := by
    cases j with
    | inl a => exact one_div_le_one_div_of_le (by norm_num) ht'
    | inr b => exact one_div_le_one_div_of_le (by norm_num) (by nlinarith : (4:ℝ) ≤ (t:ℝ)^2)
  have hx (j) : 1 ≤ w j * (t:ℝ) ^ (P j).card := by
    cases j with
    | inl a => simp [P,prescriptions,w,weights,show (t:ℝ) ≠ 0 by linarith]
    | inr b => simp [P,prescriptions,hd _ b.property,w,weights,show (t:ℝ) ≠ 0 by linarith]
  have hy (j) : ∑ p ∈ P j, ∑ i ∈ around P p, w i ≤ 1/4 := by
    refine (sum_le_sum fun p _ => bounded_load A B p t ht (ha p) (hb p)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have : ((P j).card : ℝ) ≤ 2 := by exact_mod_cast hc j
    linarith
  obtain ⟨σ,hσ,hh⟩ := avoid_patterns src dst P π hπ t (by omega)
    (fun i p _ => by have := hm p.2; have := hc i; omega) w hw hu hx hy
  refine ⟨σ,hσ,fun i hi => hh (.inl ⟨_,hi⟩) ?_,fun i k hik => hh (.inr ⟨_,hik⟩) ?_⟩
  · simp [sends,P,prescriptions]
  · simp [sends,P,prescriptions]

end LinearCycles.Tour
end
