module

public import LinearCycles.ProductTest
public import LinearCycles.ActiveRules
public import LinearCycles.FirstExperiment
public import LinearCycles.SeedTraffic

/-! A collection of arcs reveals all their labels and all seeds for turns internal to the collection. Disjoint collections reveal disjoint sets of coordinates. -/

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
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable {x : Draw X A} {b : Arc V} {L : ℝ}
variable {F : A → V → ℝ} {d : ℝ}
variable {S S' : Finset (Arc V)} {n : ℕ}

def requiredArcs : Coordinate V → Finset (Arc V)
  | .inl b => {b}
  | .inr q => ends q

def zone (S : Finset (Arc V)) : Finset (Coordinate V) :=
  univ.filter fun i => requiredArcs i ⊆ S

theorem mem_zone (i : Coordinate V) : i ∈ zone S ↔ requiredArcs i ⊆ S := by simp [zone]

theorem zone_mono (h : S ⊆ S') : zone S ⊆ zone S' :=
  fun i hi => (mem_zone i).mpr (((mem_zone i).mp hi).trans h)

theorem zone_disjoint (h : Disjoint S S') : Disjoint (zone S) (zone S') := by
  apply disjoint_left.mpr
  intro i hs ht
  have h₀ : (requiredArcs i).Nonempty := by
    cases i with
    | inl b => exact singleton_nonempty _
    | inr q => exact ⟨q.1,by simp [requiredArcs,ends]⟩
  obtain ⟨b,hb⟩ := h₀
  exact disjoint_left.mp h ((mem_zone i).mp hs hb) ((mem_zone i).mp ht hb)

theorem turn_zone (q : Turn V) : coordinates q ⊆ zone (ends q) := by
  intro i hi
  simp only [coordinates,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> simp [mem_zone,requiredArcs,ends]

theorem one_zone (b : Arc V) : ({Sum.inl b} : Finset (Coordinate V)) ⊆ zone {b} := by
  simp [mem_zone,requiredArcs]

omit [Fintype I] in
theorem tuple_zone {U : I → Finset (Arc V)} {D : I → Finset (Coordinate V)}
    (h : ∀ i, D i ⊆ zone (U i)) (t : Fin n → I) : footprint D t ⊆ zone (footprint U t) := by
  intro j hj
  obtain ⟨i,hi⟩ := (at_tuple D t j).mp hj
  exact zone_mono (fun b hb => (at_tuple U t b).mpr ⟨i,hb⟩) (h _ hi)

variable {U : I → Finset (Arc V)} {D : I → Finset (Coordinate V)}
variable {Y : I → V → Draw X A → ℝ} {a₀ r₀ : ℝ}

omit [Fintype A] in
theorem local_product (h : ∀ i, D i ⊆ zone (U i))
    (hd : ∀ i v, Depends (D i) (Y i v)) (t : Fin (n+1) → I) :
    Depends (zone (footprint U t)) (productTest U Y n a₀ r₀ t) :=
  fun _ _ he => product_dep U D Y hd _ _ _ _ _ (fun i hi => he i (tuple_zone h t hi))

end LinearCycles.Sampling
end
