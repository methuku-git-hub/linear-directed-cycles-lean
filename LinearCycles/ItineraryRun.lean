module

public import LinearCycles.ItineraryRange

/-! A positive itinerary has a consistent sequence of endpoints. Each turn contains the compulsory retained length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

variable {Y : Type} {R : Y → Digraph V} {x y z : V} {a : Y} {l m : List Y}

def Run (R : Y → Digraph V) : List Y → Digraph V
  | [] => Eq
  | a::l => fun x z => ∃ y, R a x y ∧ Run R l y z

omit [Fintype V] in
@[simp] theorem run_singleton : Run R [a] x y ↔ R a x y := by simp [Run]

omit [Fintype V] in
theorem run_append : Run R (l ++ m) x z ↔ ∃ y, Run R l x y ∧ Run R m y z := by
  induction l generalizing x with
  | nil => simp [Run]
  | cons a l ih =>
    simp only [List.cons_append,Run,ih]
    exact ⟨fun ⟨w,hw,y,hy,hz⟩ => ⟨y,⟨w,hw,hy⟩,hz⟩,fun ⟨y,⟨w,hw,hy⟩,hz⟩ => ⟨w,hw,y,hy,hz⟩⟩

namespace Itinerary
variable {s : Itinerary X K Y} {t : Itinerary X L Y}

def Runs (s : Itinerary X K Y) (R : Y → Digraph V) :=
  ∀ x y z, s.paths.value x y z ≠ 0 → Run R (s.parts z) x y

def Contains (s : Itinerary X K Y) (P : Y → Prop) := ∀ z, ∃ a ∈ s.parts z, P a

theorem runs_single (P : Paths X K A) (f : A → Y)
    (h : ∀ x y z, P.value x y z ≠ 0 → R (f z) x y) : (single P f).Runs R :=
  fun _ _ _ hz => run_singleton.mpr (h _ _ _ hz)

theorem Runs.append (hs : s.Runs R) (ht : t.Runs R) : (s.append t).Runs R := by
  intro x y z hz
  have hh : s.paths.value x z.1 z.2.1 * t.paths.value z.1 y z.2.2 ≠ 0 := hz
  exact run_append.mpr ⟨z.1,hs _ _ _ (left_ne_zero_of_mul hh),ht _ _ _ (right_ne_zero_of_mul hh)⟩

theorem Runs.either (hs : s.Runs R) (ht : t.Runs R) : (s.either t).Runs R := by
  rintro x y (z|z) hz
  · exact hs _ _ _ (fun he => hz (by change s.paths.value x y z / 2 = 0; rw [he,zero_div]))
  exact ht _ _ _ (fun he => hz (by change t.paths.value x y z / 2 = 0; rw [he,zero_div]))

theorem Runs.passage (h : s.Runs R) : s.passage.Runs R := by
  have h' : s.side.Runs R := h.either (h.append (h.append h))
  exact h'.append h'

variable {P : Y → Prop}

theorem Contains.left (hs : s.Contains P) (t : Itinerary X L Y) : (s.append t).Contains P := by
  intro z
  obtain ⟨a,ha,hp⟩ := hs z.2.1
  exact ⟨a,List.mem_append_left _ ha,hp⟩

theorem Contains.right (ht : t.Contains P) (s : Itinerary X K Y) : (s.append t).Contains P := by
  intro z
  obtain ⟨a,ha,hp⟩ := ht z.2.2
  exact ⟨a,List.mem_append_right _ ha,hp⟩

theorem Contains.passage (hs : s.Contains P) : s.passage.Contains P := by
  have h : s.side.Contains P := by
    rintro (z|z)
    · exact hs z
    exact (hs.left (s.append s)) z
  exact h.left _

end Itinerary

end LinearCycles.Sampling
end
