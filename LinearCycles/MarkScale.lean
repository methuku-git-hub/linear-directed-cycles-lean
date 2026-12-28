module

public import LinearCycles.DeepWidth

/-! Fix the powers in the level tests before choosing the common scale. The estimates allow any number of separated marks and any smaller terminal length. -/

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
open Filter
variable {F₀ : ℕ} {I₀ : ℝ}

def markFactor (N F : ℕ) := (N:ℝ)^(5*F)
def markGain (N F C : ℕ) := ((N:ℝ)^(15*F+(C+3)))⁻¹

structure MarkScale (α : ℝ) (r u C F N : ℕ) : Prop where
  large : 14+32*(r+3) ≤ N
  width : shortEnd u+2 ≤ deepWidth N
  price : ∀ D, deepWidth N ≤ D → labelPrice r α D ≤ markGain N F C^4

theorem mark_scale (ha : 0 < α) (r u C F : ℕ) :
    ∀ᶠ N : ℕ in atTop, MarkScale α r u C F N := by
  filter_upwards [eventually_ge_atTop (14+32*(r+3)),deep_large (shortEnd u+2),
    deep_price ha r ((15*F+(C+3))*4)] with N hn hw hp
  refine ⟨hn,hw,fun D hd => ?_⟩
  have hh := hp D hd
  have hu : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [markGain,inv_pow,← pow_mul,← one_div,le_div_iff₀ (by positivity)]
  exact hh

variable (h : MarkScale α r u C F₀ N)
include h

theorem MarkScale.one : 1 ≤ (N:ℝ) := by
  have := h.large
  exact_mod_cast (by omega : 1 ≤ N)

theorem MarkScale.gain : 0 < markGain N F₀ C ∧ markGain N F₀ C ≤ 1 := by
  have hu := h.one
  exact ⟨inv_pos.mpr (pow_pos (by linarith) _),inv_le_one_of_one_le₀ (one_le_pow₀ hu)⟩

theorem MarkScale.root (hr : R ≤ N) : (R:ℝ)^2 + rootCost r R C ≤ (N:ℝ)^(C+3) := by
  have he : 14+32*((r+3:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast h.large
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_le.mpr hr) (C+2)
  have ha := (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_le.mpr hr) 2).trans
    (pow_le_pow_right₀ h.one (by omega : 2 ≤ C+2))
  rw [rootCost,pow_succ _ (C+2)]
  refine (add_le_add ha (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 32*((r+3:ℕ):ℝ)))).trans ?_
  rw [← one_add_mul,mul_comm ((N:ℝ)^(C+2))]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem MarkScale.scaled (hl : 1 ≤ l) (hh : I₀ ≤ (N:ℝ)^(C+3) * markGain N F₀ C^l) :
    markFactor N F₀^l * I₀ ≤ ((N:ℝ)^(10*F₀))⁻¹ := by
  have hu := h.one
  have hp : 0 < (N:ℝ) := by linarith
  have he : markFactor N F₀ * markGain N F₀ C = ((N:ℝ)^(10*F₀+(C+3)))⁻¹ := by
    rw [markFactor,markGain,show 15*F₀+(C+3) = 5*F₀+(10*F₀+(C+3)) by omega,pow_add]
    field_simp
  refine (mul_le_mul_of_nonneg_left hh (by unfold markFactor; positivity)).trans ?_
  rw [mul_left_comm,← mul_pow,he]
  have hm : 0 ≤ ((N:ℝ)^(10*F₀+(C+3)))⁻¹ := by positivity
  have hm' : ((N:ℝ)^(10*F₀+(C+3)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu)
  refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one hm hm' (by omega : l ≠ 0))
    (by positivity : 0 ≤ (N:ℝ)^(C+3))).trans_eq ?_
  rw [pow_add _ (10*F₀)]
  field_simp

end LinearCycles.Pieces
end
