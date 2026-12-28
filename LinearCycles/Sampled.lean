module

public import LinearCycles.ListControl

/-! The sampled graph after deletions. Membership in each surviving color
set is recorded on the actual arc type. -/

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

def countIn (A M : Finset (Arc V)) := (M ∩ A).card

structure Sampled (Z : Finset V) (W : Kernel V) (B p : ℝ) (R : Bool → Finset (Arc V)) :
    Prop where
  inside : ∀ d, R d ⊆ arcs Z W
  separate : Disjoint (R false) (R true)
  node_count : ∀ v ∈ Z, ∀ d c : Bool, 9/10*(p*B) ≤ (countIn (R c) (node Z W v d) : ℝ) ∧
    (countIn (R c) (node Z W v d) : ℝ) ≤ 11/10*(p*B)
  cut_count : ∀ S ⊆ Z, ∀ d c : Bool, 9/20*(p*cost S Z W) ≤ (countIn (R c) (cut Z W S d) : ℝ) ∧
    (countIn (R c) (cut Z W S d) : ℝ) ≤ 11/20*(p*cost S Z W)

def indicator (Y : Finset (Arc V)) (e : Arc V) : ℝ := if e ∈ Y then 1 else 0

omit [Fintype V] in
theorem count_sum (Y M : Finset (Arc V)) :
    (∑ e ∈ M, indicator Y e) = (countIn Y M : ℝ) := by
  simp [indicator,countIn]

def surviving (C : Bool → ∀ e, Ω e → Prop) (U : I → Finset (Arc V))
    (Z : Finset V) (W : Kernel V) (x : ∀ e, Ω e) (a : I → ℝ) :=
  kept C (arcs Z W) U x a

omit [Fintype V] [∀ e, Fintype (Ω e)] in
theorem survives {x : ∀ e, Ω e} {a : I → ℝ} {d : Bool} {e : Arc V} :
    e ∈ surviving C U Z W x a d ↔ (e ∈ arcs Z W ∧ C d e (x e)) ∧ through U a e < 1 := by
  simp only [surviving,kept,observed,mem_filter]

omit [Fintype V] [∀ e, Fintype (Ω e)] in
theorem observed_sum (x : ∀ e, Ω e) (a : I → ℝ) (d : Bool) (M : Finset (Arc V))
    (hm : M ⊆ arcs Z W) :
    ∑ e ∈ M, indicator (surviving C U Z W x a d) e = ((kept C M U x a d).card : ℝ) := by
  rw [count_sum,countIn]
  congr 2
  ext e
  rw [mem_inter,survives,kept,mem_filter,observed,mem_filter]
  exact ⟨fun ⟨he,⟨_,h⟩,hu⟩ => ⟨⟨he,h⟩,hu⟩,fun ⟨⟨he,h⟩,hu⟩ => ⟨he,⟨hm he,h⟩,hu⟩⟩

theorem sample_network (net : Network X r τ B Z W) (hc : Counted X r B L Z W F D)
    (hτ : τ ≤ 1/10^6) (hB : 0 < B) (hL : 10^18 ≤ L) (hp : 0 < p) (hd : L^3 ≤ p*B)
    (hv : ∀ v, ((around X (100*r) v).card : ℝ) ≤ exp L)
    (hr : ∀ i, (U i).card ≤ 4) (hs : Short X r U)
    (hn : ∀ i x, 0 ≤ b i x) (hb : ∀ i, Depends (U i) (b i))
    (hμ : Intensity P C Z W p) (he : Cheap U P b Z W p)
    (hdist : ∀ e y, C false e y → ¬C true e y) :
    ∃ x : ∀ e, Ω e, ∃ a, Feasible U (fun i => b i x) a ∧ Light U b x a ∧
      Sampled Z W B p (surviving C U Z W x a) := by
  obtain ⟨x,a,ha,hl,h⟩ := simultaneous_lists U P C b net hc hτ hB hL hp hd hv hr hs hn hb hμ he
  let R := surviving C U Z W x a
  have ho (d) : Checked X r F L B p Z W D (indicator (R d)) := by
    intro l
    rw [show R d = surviving C U Z W x a d from rfl,observed_sum U C x a d _ (mask_sub _ _ _ _ _ l)]
    exact h l d
  refine ⟨x,a,ha,hl,fun d e h' => ((survives U C).mp h').1.1,disjoint_left.mpr ?_,?_,?_⟩
  · intro e ef et
    exact hdist e _ ((survives U C).mp ef).1.2 ((survives U C).mp et).1.2
  · intro v h' d c
    simpa only [count_sum,R] using checked_degree net (ho c) hτ hB hp v h' d
  intro S h' d c
  simpa only [count_sum,R] using checked_cut net hc (ho c) S h' d

end LinearCycles.Tests
end
