module

public import LinearCycles.StationaryMixed
public import LinearCycles.ScalePower

/-! The window of width ceiling of log to the power ten is measured at the common scale, even in a shorter constituent. -/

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

def deepWidth (N : ℕ) := ⌈(log (N:ℝ))^10⌉₊

theorem deep_curved (h : 1 ≤ N) (hd : deepWidth N ≤ D) :
    (log (N:ℝ))^9 ≤ curved D := by
  have hn := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast h)
  have hh := (Nat.le_ceil ((log (N:ℝ))^10)).trans (Nat.cast_le.mpr hd)
  have hu := rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 9/10)
  rw [← rpow_natCast_mul hn,show (↑(10:ℕ):ℝ)*(9/10) = ↑(9:ℕ) by norm_num,
    rpow_natCast] at hu
  exact hu

theorem deep_large (k : ℕ) : ∀ᶠ N in atTop, k ≤ deepWidth N := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop ((k:ℝ)+1))] with N hn
  change (k:ℝ)+1 ≤ log (N:ℝ) at hn
  have hh := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ log (N:ℝ))
    (by decide : (10:ℕ) ≠ 0)
  exact Nat.cast_le (α := ℝ) |>.mp ((le_trans (by linarith : (k:ℝ) ≤ log (N:ℝ)) hh).trans
    (Nat.le_ceil _))

theorem deep_saving (hδ : 0 < δ) (hB : 0 < B) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D, deepWidth N ≤ D → B * decay δ D * (N:ℝ)^k ≤ 1 := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop ((|log B|+k)/δ)),
    h.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with N hh hl hn
  change (|log B|+k)/δ ≤ log (N:ℝ) at hh
  change 1 ≤ log (N:ℝ) at hl
  intro D hd
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have ha := (pow_le_pow_right₀ hl (by decide : (2:ℕ) ≤ 9)).trans (deep_curved hn hd)
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hh) (by linarith : 0 ≤ log (N:ℝ))
  have hc := (le_abs_self (log B)).trans (le_mul_of_one_le_right (abs_nonneg _) hl)
  rw [decay,← exp_log hB,← show exp ((k:ℝ)*log (N:ℝ)) = (N:ℝ)^k by rw [exp_nat_mul,exp_log hp],← exp_add,← exp_add,exp_le_one_iff]
  linarith only [hc,hb,mul_le_mul_of_nonneg_left ha hδ.le]

theorem deep_price (ha : 0 < α) (r k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D, deepWidth N ≤ D → labelPrice r α D * (N:ℝ)^k ≤ 1 :=
  deep_saving (freeRate_pos ha) (pointCost_pos _) _

end LinearCycles.Pieces
end
