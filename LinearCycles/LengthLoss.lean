module

public import LinearCycles.GuessMix

/-! A uniform tail bound for the stopping lengths. The cutoff loses at most
the reciprocal of the smallest possible length minus one. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {I : Type} [Fintype I] {w : I → ℝ} {len : I → ℕ} {F : I → Kernel V}

theorem length_loss (inj : Function.Injective len) {m : ℕ} (hm : 1 ≤ m)
    (hl : ∀ i, m < len i) (hw : ∀ i, w i ≤ 1 / (len i : ℝ)^2) :
    ∑ i, w i ≤ 1 / (m : ℝ) := by
  let u := m + univ.sup len
  let f (k : ℕ) := -(1 / (k : ℝ))
  have hh (k : ℕ) (hk : m ≤ k) :
      1 / ((k:ℝ)+1)^2 ≤ f (k+1) - f k := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast lt_of_lt_of_le hm hk
    unfold f
    push_cast
    field_simp
    linarith
  let d (i : I) := len i - 1
  have hd (i) : d i + 1 = len i := by unfold d; have := hl i; omega
  have hi : Function.Injective d := fun i j he => inj (by rw [← hd,← hd j,he])
  have hsub : univ.image d ⊆ Ico m u := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    rw [mem_Ico]
    have he : len i ≤ univ.sup len := le_sup (f := len) (mem_univ i)
    have := hl i
    unfold d u
    omega
  calc
    _ ≤ ∑ i, (f (d i + 1) - f (d i)) := by
      refine sum_le_sum fun i _ => (hw i).trans ?_
      have he := hh (d i) (by unfold d; have := hl i; omega)
      rw [← Nat.cast_succ,Nat.succ_eq_add_one,hd] at he
      rwa [hd]
    _ = ∑ k ∈ univ.image d, (f (k+1)-f k) := (sum_image (f := fun k => f (k+1)-f k) hi.injOn).symm
    _ ≤ ∑ k ∈ Ico m u, (f (k+1)-f k) := sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => le_trans (by positivity) (hh k (mem_Ico.mp hk).1))
    _ ≤ _ := by
      rw [sum_Ico_sub f (by unfold u; omega)]
      unfold f
      linarith [show 0 ≤ 1/(u:ℝ) by positivity]

def Retain (w : I → ℝ) (len : I → ℕ) (i : I) := 1/(len i : ℝ)^2 ≤ w i

def retainedMass (p : I → Prop) [DecidablePred p] (w : I → ℝ) := ∑ i : Subtype p, w i.val

def normalize (p : I → Prop) [DecidablePred p] (w : I → ℝ) (i : Subtype p) :=
  w i.val / retainedMass p w

theorem kept_mass (inj : Function.Injective len) {m : ℕ} (hm : 1 ≤ m)
    (hl : ∀ i, m < len i) (hs : ∑ i, w i = 1) :
    1 - 1 / (m:ℝ) ≤ retainedMass (Retain w len) w := by
  let p := Retain w len
  have h := length_loss (len := fun i : {j // ¬ p j} => len i.val)
    (w := fun i : {j // ¬ p j} => w i.val) (fun _ _ he => Subtype.ext (inj he)) hm (fun i => hl i.val)
      (fun i => le_of_not_ge i.property)
  have he := Fintype.sum_subtype_add_sum_subtype p w
  rw [hs] at he
  change 1 - 1 / (m:ℝ) ≤ ∑ i : Subtype p, w i.val
  linarith

end LinearCycles.Kernel
end
