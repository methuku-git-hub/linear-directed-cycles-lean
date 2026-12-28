module

public import LinearCycles.GapHit
public import LinearCycles.RawMoments

/-! A raw pair of slots can be summed by the original starting vertex. Conditioning the translating automorphism on that vertex is unnecessary because a change of initial frame leaves the raw law invariant. -/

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
open Tests

def rawSlots (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) (m : ℕ)
    (i : Pair p.radius) (a b : V) (g : Aut X) :=
  avg (model ht e p w).law m (fun x =>
    atVertex a (g • initial e p.radius i.1.val x) * atVertex b (g • finalAt ht e p.radius i.2.val x))

theorem rawSlots_align (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (m : ℕ) (i : Pair p.radius) (a b : V) (g : Aut X) :
    rawSlots ht e p w m i a b g = rawSlots ht e p w m i a b (shift ht e (g • e)) := by
  let D := model ht e p w
  let f := align ht e g
  have hf : f • e = e := align_root ht e g
  have he (v : V) : shift ht e (g • e) • f • v = g • v := by
    rw [show f = (shift ht e (g • e))⁻¹ * g from rfl,mul_smul,smul_inv_smul]
  unfold rawSlots
  symm
  rw [← turn_avg (rotate f) D.law (preserved ht e p w f hf).raw]
  exact avg_congr _ fun x _ => by rw [initial_turn _ _ _ f hf,final_turn ht e _ _ f hf,he,he]

theorem sampled_sum (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (i : Slots p.horizon (p.radius+3)) (a b : V) :
    sampled ht e p.radius p.horizon p.tags w i a b =
      ∑ v, rawSlots ht e p w (gap i) i.2 a b (shift ht e v) := by
  rw [← flat_sum ht e (fun v => rawSlots ht e p w (gap i) i.2 a b (shift ht e v))]
  unfold sampled stationary
  congr 1
  apply Law.congr
  intro g _
  rw [← rawSlots_align]
  unfold rawSlots avg Law.prob
  apply Law.congr
  intro z _
  simp only [first,last,atVertex]
  by_cases h₁ : g • initial e p.radius i.2.1.val (List.ofFn z) = a <;>
    by_cases h₂ : g • finalAt ht e p.radius i.2.2.val (List.ofFn z) = b <;> simp [h₁,h₂]

omit [Fintype V] in
theorem initial_zero (e : V) (x : List (Letters X p)) : initial e p.radius 0 x = e := by
  cases x <;> rfl

theorem terminal_slot (hq : w ∈ domain (Edge X)) (hx : Supported ht e p.radius p.tags w x) :
    finalAt ht e p.radius (p.radius+1) x = endpoint ht e x := by
  induction x using List.reverseRecOn with
  | nil => simp [finalAt,endpoint,frame]
  | append_singleton x a _ =>
    rw [final_append _ _ _ _ _ (by simp),endpoint_append,endpoint_one,finalAt]
    exact congrArg (_ • ·) (slot_end ht hq (hx a (by simp)))

end LinearCycles.Pieces
end
