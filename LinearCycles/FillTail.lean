module

public import LinearCycles.WordGuess
public import LinearCycles.RetainedTools

/-! The split point may depend on both the cut position and the intervening length. Separate charges which do not see the incoming frame from those which do. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}
open Tests
variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}

abbrev Charge (X : Digraph V) (p : Plan) :=
  ℕ → List (Letters X p) → List (Letters X p) → List (Letters X p) → ℝ

abbrev GuessCost (X : Digraph V) (p : Plan) := Aut X → Charge X p

def freeMean (D : Model (Letters X p) V) (A : Charge X p) (i : ℕ) (r y : List (Letters X p)) :=
  if r.length ≤ i+1 then D.keptAvg (i+1-r.length) (fun x => A i x r y) else 0

def paidMean (ht : VertexTransitive X) (e : V) (D : Model (Letters X p) V)
    (n t : ℕ) (h : Aut X) (B : GuessCost X p) (i m : ℕ) (r y : List (Letters X p)) :=
  if t^2 ≤ i ∧ m ≤ t then D.keptAvg (n-(i+1-m)) (fun z =>
    D.keptAvg (i+1-m) (fun x => B (h * frame ht e z) i x r y)) else 0

def earlyCut (t i : ℕ) : ℝ := if i < t^2 then 1 else 0

def Covers (ht : VertexTransitive X) (e : V) (U : V → Finset V) (t : ℕ)
    (A : Charge X p) (B : GuessCost X p) :=
  ∀ (g : Aut X) (i : ℕ) (x r y : List (Letters X p)),
    t^2 ≤ i → r.length ≤ t → x.length = i+1-r.length →
    hitList ht e g U x (r++y) ≤ A i x r y + B g i x r y

variable {A₀ : Charge X p} {B₀ : GuessCost X p}

omit [Fintype V] in
theorem hit_append (ht : VertexTransitive X) (e : V) (h : Aut X) (U : V → Finset V)
    (z x y : List (Letters X p)) :
    hitList ht e h U (z++x) y = hitList ht e (h*frame ht e z) U x y := by
  simp only [hitList,List.append_assoc,endpoint_append,mul_smul]

theorem Covers.fill (h : Covers ht e U t A₀ B₀) (hA : ∀ i x r y, 0 ≤ A₀ i x r y)
    (hb : D.Before ε R) (he : ε ≤ 1/2) (hn : n < R) (hi : i+1 ≤ n)
    (hr : r'.length ≤ t) (y : List (Letters X p)) (g : Aut X) :
    D.keptAvg n (fun x => hitList ht e g U x (r'++y)) ≤ earlyCut t i +
      2*(freeMean D A₀ i r' y + paidMean ht e D n t g B₀ i r'.length r' y) := by
  by_cases hh : t^2 ≤ i
  · have hm : r'.length ≤ i+1 := by nlinarith
    simp only [earlyCut,ite_eq_right (not_lt.mpr hh),zero_add,freeMean,ite_eq_left hm,
      paidMean,ite_eq_left (And.intro hh hr)]
    refine le_trans (D.kept_split_at hb he hn (by omega : i+1-r'.length ≤ n)
      (fun x => show 0 ≤ hitList ht e g U x (r'++y) by unfold hitList inList; split <;> norm_num))
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hp := (hb (n-(i+1-r'.length)) (by omega)).1
    rw [← D.kept_const hp (D.keptAvg (i+1-r'.length) (fun x => A₀ i x r' y)),← D.kept_plus]
    apply D.kept_mono
    intro z _
    rw [← D.kept_plus]
    exact D.kept_mono fun x hx => (hit_append _ _ _ _ _ _ _).trans_le (h _ _ x r' y hh hr hx)
  have ha : 0 ≤ freeMean D A₀ i r' y := by
    unfold freeMean
    split
    · exact D.kept_nn _ fun x => hA i x r' y
    exact le_rfl
  simp only [earlyCut,ite_eq_left (lt_of_not_ge hh),paidMean,hh,false_and,ite_false,add_zero]
  refine (D.kept_le (hb n hn).1 (c := 1) ?_).trans (by linarith)
  intro x _
  unfold hitList inList
  split <;> norm_num

end LinearCycles.Pieces
end
