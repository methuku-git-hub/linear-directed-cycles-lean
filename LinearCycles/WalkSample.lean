module

public import LinearCycles.PairMean

/-! Build each walk on its two sampled endpoints. The site set is
empty on repeated arcs, rejected triples and unsupported coordinates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

open Prune
variable {D τ B : ℝ} {K : Kernel V} {T : Triple V} {E : Digraph V} {o : V}
variable {J : Arc V → V → ℝ} {p : ℝ}
  {e f : Arc V}

def loc (X : Digraph V) (x : Arc V → Choice X) (e : Arc V) := endpoint e (x e)

def ready (T : Triple V) (J : Arc V → V → ℝ) (e f : Arc V) (u v : V) :=
  e ≠ f ∧ J e u ≠ 0 ∧ J f v ≠ 0 ∧ T u e.2 v ≠ 0

def track (X : Digraph V) (r : ℕ) (T : Triple V) (J : Arc V → V → ℝ)
    (x : Arc V → Choice X) (e f : Arc V) : Set V :=
  if ready T J e f (loc X x e) (loc X x f) then
    routeSet X (6*r) (seed (x e)) (loc X x e) (loc X x f) else ∅

omit [Fintype V] in
theorem track_repeat (X : Digraph V) (r : ℕ) (T : Triple V) (J : Arc V → V → ℝ)
    (x : Arc V → Choice X) (e : Arc V) : track X r T J x e e = ∅ := by
  simp [track,ready]

variable (h : Frame X r K D τ B T E Z)
include h

theorem Frame.route_ok {u j v : V} (ht : T u j v ≠ 0) : ReachWithin X (6*r) u v := by
  have he := (h.pr.discrete u j v).resolve_left ht
  have hn := mul_ne_zero_iff.mp (show Q K u j * Q K j v ≠ 0 from he ▸ ht)
  exact ((h.span.Q _ _ hn.1).trans (h.span.Q _ _ hn.2)).mono (by omega)

theorem Frame.track_local (o : V) : LocalWalk (loc X) (track X r T (joint T Z o)) X r := by
  constructor
  · intro x y e he; simp only [loc,he]
  · intro x y e f he hf
    exact congrArg₂ (fun a b : Choice X =>
      if ready T (joint T Z o) e f (endpoint e a) (endpoint f b) then
        routeSet X (6*r) (seed a) (endpoint e a) (endpoint f b) else ∅) he hf
  intro x e f z hz
  rw [track] at hz
  split at hz
  next hc =>
    obtain ⟨l,hl,h₁,h₂⟩ := translated_route (h.route_ok hc.2.2.2) (seed (x e))
    obtain ⟨hu,hv⟩ := piece_near hl h₁ (h₂ z hz)
    exact ⟨((h.joint_loc hc.2.1).trans hu).mono (by omega),
      ((h.joint_loc hc.2.2.1).trans hv).mono (by omega)⟩
  exact False.elim hz

theorem Frame.realized (x : Arc V → Choice X) (e f : Arc V)
    (hc : ready T (joint T Z o) e f (loc X x e) (loc X x f)) :
    ∃ l, Piece X (track X r T (joint T Z o) x e f) (loc X x e) (loc X x f) l := by
  rw [track,ite_eq_left hc]
  obtain ⟨l,hl,_⟩ := translated_route (h.route_ok hc.2.2.2) (seed (x e))
  exact ⟨l,hl⟩

end LinearCycles.Tests
end
