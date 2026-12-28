module

public import LinearCycles.ExteriorEnds
public import LinearCycles.StationPool
public import LinearCycles.OrbitLoss

/-! An exterior class of positive mass can be represented by any one member for endpoint tests. The resulting masses are bounded by the unconditioned kernel. -/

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

open Tests Sampling
variable {Λ : Finset ((ℕ × ℕ) × Finset (CutWord X p R c))}
namespace CoreFamily
variable (h : CoreFamily ht e p R c w C n Λ) (hf : ∀ z : Λ, FitsCore R c z.val.1)
    (a₀ : Fin (c.right+1))

include h in
theorem inhabited (z : Λ) : z.val.2.Nonempty := by
  obtain ⟨o,ho,_⟩ := exists_ne_zero_of_sum_ne_zero (h.block z).pos.ne'
  exact ⟨o,ho⟩

def witness (h : CoreFamily ht e p R c w C n Λ) (z : Λ) : CutWord X p R c :=
  (h.inhabited z).choose

def start (h : CoreFamily ht e p R c w C n Λ) (z : Λ) := leftEnd ht e (h.witness z)
def finish (h : CoreFamily ht e p R c w C n Λ) (a₀ : Fin (c.right+1)) (z : Λ) :=
  rightEnd ht e a₀ (h.witness z)
def weight (_h : CoreFamily ht e p R c w C n Λ) (z : Λ) :=
  Extraction.mass (cutLaw ht e p R c w).mass z.val.2

include hf

theorem endpoints (z : Λ) (ho : o ∈ z.val.2) :
    h.start z = leftEnd ht e o ∧ h.finish a₀ z = rightEnd ht e a₀ o :=
  cut_frozen (hf z) a₀ ((h.block z).same _ (h.inhabited z).choose_spec _ ho)

theorem assess (f : V → V → ℝ) (hn : ∀ u v, 0 ≤ f u v) :
    exteriorMean ht e w Λ (fun g z => f (g • h.start z) (g • h.finish a₀ z)) ≤
    (stationLaw ht e p R c w).mean
      (fun y => f (y.1 • leftEnd ht e y.2) (y.1 • rightEnd ht e a₀ y.2)) := by
  refine h.pool (fun _ => hn _ _) (fun g z => ?_)
  rw [classMean,le_div_iff₀ (h.block z).pos,mul_comm,Extraction.mass,Finset.sum_mul]
  exact (sum_congr rfl fun o ho => by
    obtain ⟨hl,hr⟩ := h.endpoints hf a₀ z ho
    rw [hl,hr]).le

theorem upper (u v : V) :
    Paths.translates X h.weight h.start (h.finish a₀) u v ≤ cutAt ht e p R c w a₀ u v := by
  have h₀ := h.assess hf a₀ (fun x y => if x = u ∧ y = v then 1 else 0)
    (by intros; split <;> norm_num)
  rw [cutAt,cutKernel,stationary_mass]
  refine mul_le_mul_of_nonneg_left (h₀.trans_eq ?_) (Nat.cast_nonneg _)
  apply Law.congr
  intro y _
  simp only [located,leftEnd,rightEnd]
  by_cases h' : y.1 • leftVertex ht e p R y.2.1.val y.2.2 = u ∧
      y.1 • vertex ht e p R (R-a₀.val) y.2.2 = v <;> simp [h']

end CoreFamily

end LinearCycles.Pieces
end
