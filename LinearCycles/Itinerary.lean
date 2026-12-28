module

public import LinearCycles.TurnPaths
public import LinearCycles.PathBlend

/-! A recorded walk carries the ordered list of its constituents. Loss, number of constituents and the expected sum of a nonnegative cost behave well under concatenation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

structure Itinerary (X : Digraph V) (K : Kernel V) (B : Type) where
  Ω : Type
  [finite : Fintype Ω]
  paths : Paths X K Ω
  parts : Ω → List B

attribute [instance] Itinerary.finite

namespace Itinerary
variable (s : Itinerary X K B) (t : Itinerary X L B)
    {f : B → ℝ} {n l : ℕ}

def cost (f : B → ℝ) (z : s.Ω) := ((s.parts z).map f).sum
def bill (f : B → ℝ) := s.paths.bill (s.cost f)
def loss := s.paths.loss
def width (n : ℕ) := ∀ z, (s.parts z).length ≤ n

theorem entry_sum (f : B → ℝ) (z : s.Ω) :
    (∑ i, f ((s.parts z).get i)) = s.cost f z := by
  have he := congrArg (fun w => (w.map f).sum) (List.ofFn_get (s.parts z))
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def,cost] using he

theorem cost_nn (hf : ∀ z, 0 ≤ f z) (z : s.Ω) : 0 ≤ s.cost f z := by
  rw [← entry_sum]
  exact sum_nonneg fun _ _ => hf _

def single (P : Paths X K A) (b : A → B) : Itinerary X K B where
  Ω := A
  paths := P
  parts z := [b z]

theorem single_bill (P : Paths X K A) (b : A → B) (f : B → ℝ) :
    (single P b).bill f = P.bill (fun z => f (b z)) := by
  have he : (single P b).cost f = (fun z : A => f (b z)) := by
    funext z
    simp [cost,single]
  rw [bill,he]
  rfl

def append : Itinerary X (conv K L) B where
  Ω := V × s.Ω × t.Ω
  paths := s.paths.join t.paths
  parts z := s.parts z.2.1 ++ t.parts z.2.2

theorem append_width (hs : s.width n) (ht : t.width l) :
    (s.append t).width (n+l) := by
  intro z
  exact (List.length_append (as := s.parts z.2.1) (bs := t.parts z.2.2)).trans_le
    (Nat.add_le_add (hs _) (ht _))

theorem append_loss : (s.append t).loss ≤ s.loss + t.loss := s.paths.join_loss t.paths

theorem append_bill (hf : ∀ z, 0 ≤ f z) :
    (s.append t).bill f ≤ s.bill f + t.bill f := by
  have he : (s.append t).cost f = Paths.added (s.cost f) (t.cost f) (V := V) := by
    funext z
    simp [cost,append,Paths.added]
  rw [bill,he]
  exact s.paths.join_bill t.paths (s.cost_nn hf) (t.cost_nn hf)

end Itinerary

end LinearCycles.Sampling
end
