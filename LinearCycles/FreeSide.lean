module

public import LinearCycles.FreeBudget

/-! Integrate the unused part of a free side. For the reverse direction the total incoming mass is one by transitivity. Each encounter charge loses at most a factor two. -/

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

abbrev oneTest (X : Digraph V) (p : Plan) : WordTest X p := fun _ _ => 1
def sideTest (ht : VertexTransitive X) (e : V) (p : Plan) (D : ℕ)
    (f : V → ℝ) (dir : Bool) (N : ℕ) : WordTest X p :=
  fun g x => exp (Encounters.rate ((p.radius+3:ℕ):ℝ) D * Encounters.total (readHits ht e f dir g x) N)

omit [Fintype V] in
theorem side_covariant (ht : VertexTransitive X) (e : V) (p : Plan) (D : ℕ)
    (f : V → ℝ) (dir : Bool) (N : ℕ) :
    Covariant ht e (sideTest ht e p D f dir N) := by
  intro g x
  rw [sideTest,sideTest,hits_aligned]

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.free_one (hm : m < R) (dir : Bool) (v : V) :
    freePay ht e p w dir m v (oneTest X p) = 1 := by
  let D := model ht e p w
  have hp := (s.advance.1 m hm).1
  cases dir
  · change (∑ b, forwardPay ht e w _ m (shift ht e b) (endsAt ht e v (oneTest X p))) = 1
    have he (b : V) : forwardPay ht e w (fun _ => 1) m (shift ht e b) (endsAt ht e v (oneTest X p)) =
        D.moveRow ht e m b v / D.sigma m := by
      apply congrArg (· / D.sigma m)
      refine avg_congr _ fun x _ => ?_
      simp only [endsAt,oneTest,atVertex,atEnd,eq_inv_smul_iff,mul_ite,mul_one,mul_zero]
      rfl
    simp only [he,← Finset.sum_div]
    rw [(framed ht e p w).col ht m v,div_self hp.ne']
  simp only [freePay,readPay,ite_true,forwardPay,oneTest,one_mul]
  exact D.kept_const hp _

variable (h : FreeBudget ht e p w dir N D f J) (hn : N < R)
include h hn

theorem FreeBudget.long_charge (v : V) (hi : i ≤ N) :
    freePay ht e p w dir N v (hitCharge ht e p ((p.radius+3:ℕ):ℝ) D f dir i) ≤
      2 * paidHit ht e w (fun _ : List (Letters X p) => 1) dir D ((p.radius+3:ℕ):ℝ)
        f (fun _ => 1) v i := by
  let M := ((p.radius+3:ℕ):ℝ)
  let H := hitCharge ht e p M D f dir i
  have ha : ∀ g x, 0 ≤ H g x := hitCharge_nn ht e h.nn p M D dir i
  have hu : ∀ g x, 0 ≤ oneTest X p g x := fun _ _ => zero_le_one
  have hr := s.free_one (by omega : N-i < R) dir
  rw [paidHit,one_mul,← mul_one (readPay _ _ _ _ dir i _ _)]
  cases dir
  · conv_lhs => rw [← Nat.sub_add_cancel hi]
    exact s.reverse_product h.factor hu ha ha (by omega : N-i+i < R)
      (fun g x y _ hy => by rw [show oneTest X p g x = 1 from rfl,one_mul]; exact charge_suffix ht e M D f g x hy.ge)
      (charge_covariant _ _ _ _ _ _ _ _) (fun b => (hr b).le) v
  conv_lhs => rw [← show i+(N-i) = N by omega]
  exact s.forward_product h.factor ha hu ha (by omega : i+(N-i) < R)
    (fun g x y hx _ => by rw [show oneTest X p (g * frame ht e x) y = 1 from rfl,mul_one]; exact charge_prefix ht e M D f g hx.ge y)
    (fun _ _ => rfl) (fun b => (hr b).le) _

theorem FreeBudget.side (v : V) :
    freePay ht e p w dir N v (sideTest ht e p D f dir N) ≤ 12 := by
  let H := hitCharge ht e p ((p.radius+3:ℕ):ℝ) D f dir
  refine (readPay_mono h.factor w dir v (P := sideTest ht e p D f dir N)
    (Q := fun g x => ∑ i ∈ Finset.range (N+1), H i g x) (fun g x _ => h.delay g x N)).trans ?_
  rw [readPay_sum _ _ _ _ _ _ _ _ H]
  refine (sum_le_sum fun i hi => h.long_charge s hn v (Nat.le_of_lt_succ (mem_range.mp hi))).trans ?_
  rw [← Finset.mul_sum]
  linarith only [h.six s hn v]

end LinearCycles.Pieces
end
