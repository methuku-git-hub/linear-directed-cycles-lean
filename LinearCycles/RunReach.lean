module

public import LinearCycles.ItineraryRun
public import LinearCycles.Levels

/-! A run of constituent relations gives reachability whenever each individual occurrence has a realization. Empty initial or terminal sublists are allowed. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Finset
open scoped Classical

variable {V : Type} {X : Digraph V} {x y z : V} {m k r b : ℕ}

open Sampling

theorem run_reach {Y : Type} {R : Y → Digraph V} {l : List Y} (h : Run R l x y)
    (hh : ∀ (p : List Y) (a : Y) (q : List Y), l = p ++ a::q →
      ∀ u v, R a u v → Reachable X u v) : Reachable X x y := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    rw [h]
    exact .refl
  | cons a l ih =>
    obtain ⟨z,hz,hz'⟩ := h
    exact Relation.ReflTransGen.trans (hh [] a l rfl x z hz)
      (ih hz' (fun p t q he => hh (a::p) t q (by rw [he]; rfl)))

theorem Levels.link.relabel {A B : Levels V} (h : A.link X x y)
    (f : ℕ → ℕ) (hf : ∀ v a, A v a → B v (f a)) : B.link X x y := by
  obtain ⟨⟨a,ha⟩,hp⟩ := h
  refine ⟨⟨f a,hf _ _ ha⟩,?_⟩
  induction hp with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨hu,d,hv,hw⟩ := he
    exact .tail ih ⟨hu,f d,hf _ _ hv,hf _ _ hw⟩

theorem Levels.link.extend {A : Levels V} {v : V} (h : A.link X x y)
    (hi : Reachable (A.edge X) z x) (hf : Reachable (A.edge X) y v) :
    A.link X z v := by
  refine ⟨?_,Relation.ReflTransGen.trans hi (Relation.ReflTransGen.trans h.2 hf)⟩
  have he : x ∈ A.vertices := h.1
  clear h
  induction hi with
  | refl => exact he
  | tail _ h' ih =>
    obtain ⟨a,ha,_⟩ := h'.2
    exact ih ⟨a,ha⟩

end LinearCycles
end
