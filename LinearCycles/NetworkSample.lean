module

public import LinearCycles.TestBudget

/-! Joint sampling for all the cut and degree constraints of a weighted
network. The two colors have the same marginal on every positive arc. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
open Allocation
variable {W : Kernel V} {L B τ : ℝ} {D : Record.Decoder V}
  {I : Type} [Fintype I] (U : I → Finset (Arc V))
open Law
variable {Ω : Arc V → Type} [∀ e, Fintype (Ω e)]
  (P : ∀ e, Law (Ω e)) (C : Bool → ∀ e, Ω e → Prop)
  (b : I → (∀ e, Ω e) → ℝ) {p : ℝ}

def Intensity (Z : Finset V) (W : Kernel V) (p : ℝ) :=
  ∀ e ∈ arcs Z W, ∀ d, (P e).prob (C d e) = p * W e.1 e.2

def Cheap (Z : Finset V) (W : Kernel V) (p : ℝ) :=
  ∀ e ∈ arcs Z W, through U (fun i => (independent P).mean (b i)) e ≤ p * W e.1 e.2 / 1000

omit [Fintype V] in
theorem expected_sum (h : Intensity P C Z W p) (M : Finset (Arc V))
    (hm : M ⊆ arcs Z W) (d : Bool) :
    expected P (C d) M = p * ∑ e ∈ M, W e.1 e.2 := by
  rw [expected,Finset.mul_sum]
  exact sum_congr rfl fun e he => h e (hm he) d

omit [Fintype V] in
theorem line_subset (H : V → V → Prop) : line Z W H ⊆ arcs Z W := filter_subset _ _

theorem mask_sub (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ) (W : Kernel V)
    (l : Test Z A) : mask X r D L W l ⊆ arcs Z W := by
  rcases l with ⟨i|a,d⟩
  · exact line_subset (fun x y => if d then x = i.val else y = i.val)
  exact line_subset (side X r D (10^9*L) Z a.val (d = true))

theorem simultaneous_lists (net : Network X r τ B Z W) (hc : Counted X r B L Z W F D)
    (hτ : τ ≤ 1/10^6) (hB : 0 < B) (hL : 10^18 ≤ L) (hp : 0 < p) (hd : L^3 ≤ p*B)
    (hv : ∀ v, ((around X (100*r) v).card : ℝ) ≤ exp L)
    (hr : ∀ i, (U i).card ≤ 4) (hs : Short X r U)
    (hn : ∀ i x, 0 ≤ b i x) (hb : ∀ i, Depends (U i) (b i))
    (hμ : Intensity P C Z W p) (he : Cheap U P b Z W p) :
    let Y := admissible X r D L B Z W F
    ∃ x : ∀ e, Ω e, ∃ a, Feasible U (fun i => b i x) a ∧ Light U b x a ∧
      ∀ l : Test Z Y, ∀ d, let M := mask X r D L W l
        |((kept C M U x a d).card : ℝ) - p * ∑ e ∈ M, W e.1 e.2| ≤
          p * budget X r D L W l / 20 := by
  intro Y
  let M := fun l : Test Z Y => mask X r D L W l
  let T := fun l : Test Z Y => p * budget X r D L W l
  have hm (l) : M l ⊆ arcs Z W := mask_sub _ _ _ _ _ _
  have ha (a) (h : a ∈ Y) := (mem_filter.mp h).2.1
  have ht (l) : p * (∑ e ∈ M l, W e.1 e.2) ≤ T l :=
    mul_le_mul_of_nonneg_left (mask_sum net D L l) hp.le
  have em (l d) := expected_sum P C hμ (M l) (hm l) d
  have hj (l) : ∑ j ∈ M l, through U (fun i => (independent P).mean (b i)) j ≤ T l/1000 := by
    refine (sum_le_sum fun j hj => he j (hm l hj)).trans ?_
    rw [← Finset.sum_div,← Finset.mul_sum]
    exact div_le_div_of_nonneg_right (ht l) (by norm_num)
  obtain ⟨x,a,hx,hi,hh⟩ := sample_lists P C U b M T hr hn hb
    (fun l d => (em l d).trans_le (ht l)) hj (6*L) (by linarith)
    places (nearTests X r Z Y)
    (fun i j _ => scope_disjoint U hs net.localArc D L i j)
    (size_pos (fun a e => (ha a e).inhabited))
    (index_count (by linarith) hv ha hc.number) (threshold net hτ hB hL hp hd D)
  exact ⟨x,a,hx,hi,fun l d => by simpa only [em] using hh l d⟩

end LinearCycles.Tests
end
