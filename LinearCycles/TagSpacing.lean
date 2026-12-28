module

public import LinearCycles.TripleTags

/-! Impose the spacing constraint on the smallest word containing the three
internal tags. Their positions start at zero, immediately after the first letter. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} (B : Finset ℕ) (tag : A → ℕ) {n k : ℕ}

def large (tag : A → ℕ) (H : ℕ) (a : A) := H ≤ tag a
def active (B : Finset ℕ) (n : ℕ) := B.filter fun H => n ≤ H^10 + 2

def Violation (B : Finset ℕ) (tag : A → ℕ) (x : List A) :=
  ∃ H ∈ active B x.length, ∃ S ∈ (range (x.length - 1)).powersetCard 3,
    0 ∈ S ∧ x.length - 2 ∈ S ∧ inspect (flag (large tag H)) 1 0 S x = 1

def spacing (B : Finset ℕ) (tag : A → ℕ) (x : List A) : ℝ :=
  if Violation B tag x then 0 else 1

theorem spacing_unit (x : List A) : 0 ≤ spacing B tag x ∧ spacing B tag x ≤ 1 := by
  unfold spacing; split <;> norm_num

theorem spacing_short {x : List A} (h : x.length ≤ 3) : spacing B tag x = 1 := by
  apply ite_eq_right
  rintro ⟨_,_,S,hS,_⟩
  obtain ⟨ha,hb⟩ := mem_powersetCard.mp hS
  have hc := card_le_card ha
  rw [card_range] at hc
  omega

theorem spacing_charge (x : List A) :
    1 - spacing B tag x ≤ ∑ H ∈ active B x.length, triples (large tag H) x.length x := by
  unfold spacing
  split
  next h =>
    obtain ⟨H,hH,S,hS,_,_,he⟩ := h
    rw [sub_zero,← he]
    have hs : S ∈ (range x.length).powersetCard 3 := by
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hS
      exact mem_powersetCard.mpr ⟨h₁.trans (range_mono (Nat.sub_le _ _)),h₂⟩
    exact (single_le_sum (f := fun s => inspect (flag (large tag H)) 1 0 s x)
      (fun _ _ => inspect_nonneg (flag_nonneg _) _ _ _ _) hs).trans
        (single_le_sum (fun _ _ => triples_nonneg _ _ _) hH)
  rw [sub_self]
  exact sum_nonneg fun _ _ => triples_nonneg _ _ _

variable [Fintype A] (P : Law A) {ε : ℝ} {f : List A → ℝ}

def tag_price (B : Finset ℕ) (tag : A → ℕ) (P : Law A) (n : ℕ) :=
  ∑ H ∈ active B n, (n:ℝ)^3 * (4*P.prob (large tag H))^3

theorem tag_price_nonneg (n : ℕ) : 0 ≤ tag_price B tag P n := by
  apply sum_nonneg
  intro H _
  have := (P.prob_range (large tag H)).1
  positivity

theorem spacing_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (h₁ : ∀ x, x.length = 1 → f x = 1)
    (he : ε ≤ 1/2) (hj : ∀ i < n, Joined P f ε i) (hk : 0 < k) (hk' : k < n) :
    avg P n (fun x => strict f x * (1 - spacing B tag x)) ≤
      tag_price B tag P n * total P f k * total P f (n-k) := by
  calc
    _ ≤ avg P n (fun x => ∑ H ∈ active B n, strict f x * triples (large tag H) n x) := by
      apply avg_mono
      intro x hx
      rw [← Finset.mul_sum,← hx]
      exact mul_le_mul_of_nonneg_left (spacing_charge B tag x) (strict_mem hf x).1
    _ ≤ _ := by
      rw [avg_sum P n _ (fun H x => strict f x * triples (large tag H) n x),
        tag_price,Finset.sum_mul,Finset.sum_mul]
      exact sum_le_sum fun H _ => triples_bound P hf h₁ he hj hk hk' _

end LinearCycles.Intervals
end
