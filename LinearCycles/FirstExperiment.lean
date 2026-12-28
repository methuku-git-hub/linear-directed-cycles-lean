module

public import LinearCycles.DrawCoordinates
public import LinearCycles.BridgeTally

/-! The first sample is an independent family of colored arcs and turn seeds. A single seed supplies the conditional draw for each possible endpoint pair. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o e : V} {f : A → ℝ} {g : Turn V → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V}

abbrev Coordinate (V : Type) := Arc V ⊕ Turn V
abbrev Seed (V A : Type) := V × V → Option A

def Outcome (X : Digraph V) (A : Type) : Coordinate V → Type
  | .inl _ => Choice X
  | .inr _ => Seed V A

instance outcomes (X : Digraph V) (A : Type) [Fintype A] (i : Coordinate V) :
    Fintype (Outcome X A i) := by
  cases i with
  | inl e => exact inferInstanceAs (Fintype (Choice X))
  | inr q => exact inferInstanceAs (Fintype (Seed V A))

abbrev Draw (X : Digraph V) (A : Type) := ∀ i, Outcome X A i

variable (P : Paths X (two (Q K)) A) (a : Rates p J)

def seedLaw : Law (Seed V A) :=
  independent (fun z : V × V => P.bridge z.1 z.2)

def sample : ∀ i, Law (Outcome X A i) := by
  intro i
  cases i with
  | inl e => exact arcLaw X a e
  | inr q => exact seedLaw P

def choices (x : Draw X A) (e : Arc V) : Choice X := x (.inl e)
def seeds (x : Draw X A) (q : Turn V) : Seed V A := x (.inr q)

theorem seed_mean (u v : V) (F : Option A → ℝ) :
    (seedLaw P).mean (fun s => F (s (u,v))) = (P.bridge u v).mean F :=
  coordinate_mean (fun z : V × V => P.bridge z.1 z.2) (u,v) F

theorem arc_mean (e : Arc V) (F : Choice X → ℝ) :
    (independent (sample P a)).mean (fun x => F (choices x e)) = (arcLaw X a e).mean F :=
  coordinate_mean (sample P a) (.inl e) F

theorem turn_mean (hd : q.1 ≠ q.2) (F : Choice X → Choice X → Seed V A → ℝ) :
    (independent (sample P a)).mean (fun x => F (choices x q.1) (choices x q.2) (seeds x q)) =
      (arcLaw X a q.1).mean (fun y => (arcLaw X a q.2).mean
        (fun z => (seedLaw P).mean (F y z))) :=
  three_draws (sample P a) (.inl q.1) (.inl q.2) (.inr q)
    (by simp [hd]) (by simp) (by simp) F

theorem choices_law (f : (Arc V → Choice X) → ℝ) :
    (independent (sample P a)).mean (fun x => f (choices x)) =
      (independent (arcLaw X a)).mean f := by
  let g (x : (Arc V → Choice X) × (Turn V → Seed V A)) : Draw X A :=
    fun i => match i with
    | .inl e => x.1 e
    | .inr q => x.2 q
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => ?_,fun x => ⟨(choices x,seeds x),?_⟩⟩
    · exact Prod.ext (funext fun e => congrFun h (.inl e)) (funext fun q => congrFun h (.inr q))
    funext i
    cases i <;> rfl
  let R := independent (fun _ : Turn V => seedLaw P)
  rw [Law.mean,← Fintype.sum_bijective g hg _ (fun x => (independent (sample P a)).mass x * f (choices x))
    (fun _ => rfl),Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  have he (z : Turn V → Seed V A) : (independent (sample P a)).mass (g (y,z)) =
      (independent (arcLaw X a)).mass y * R.mass z := by
    change (∏ i, (sample P a i).mass (g (y,z) i)) = _
    rw [Fintype.prod_sum_type]
    rfl
  simp_rw [he]
  change (∑ z, _ * R.mass z * f y) = _
  rw [← Finset.sum_mul,← Finset.mul_sum,R.norm,mul_one]

end LinearCycles.Sampling
end
