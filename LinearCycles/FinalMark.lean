module

public import LinearCycles.SetTagCost
public import LinearCycles.RetainedMean

/-! The last tag is independent of the remaining data of a retained word. Expanding at the last letter works even when a particular tag has probability zero. -/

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
variable {A : Type} [Fintype A]

def lastMark (x : List (A × Option T)) := x.getLast?.bind Prod.snd

omit [Fintype A] [Fintype T] in
theorem last_mark (x : List (A × Option T)) (a : A) (u : Option T) :
    lastMark (x++[(a,u)]) = u := by simp [lastMark]

theorem final_mark_avg [DecidableEq T] (P : Law A) (Q : Law (Option T)) {F : List (A × Option T) → ℝ}
    (hf : FreeTag F) (t : Option T) (hn : 0 < n) :
    avg (tensor P Q) n (fun x => if lastMark x = t then F x else 0) =
      Q.mass t * avg (tensor P Q) n F := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one,avg_append,avg_append,← avg_scale]
  apply avg_congr
  intro x _
  rw [singleton_avg,singleton_avg,tensor_mean,tensor_mean,← P.scale]
  apply P.congr
  intro a _
  have hh : Q.mean (fun u => F (x++[(a,u)])) = F (x++[(a,t)]) :=
    (Q.congr (g := fun _ => F (x++[(a,t)])) (fun u _ => hf x a u t)).trans (Q.mean_const _)
  rw [hh]
  simp [last_mark,Law.mean,mul_ite]

theorem final_mark_kept (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    {F : List (Letters X p) → ℝ} (hf : FreeTag F) (t : Option p.sizes) (hn : 0 < n) :
    let D := model ht e p w
    D.keptAvg n (fun x => if lastMark x = t then F x else 0) =
      p.tags.mass t * D.keptAvg n F := by
  let D := model ht e p w
  have he : FreeTag (insertTest D.test F) := by
    intro x a t u
    have hh : FreeTag (weight D.test) := free_weight ht e p w
    rw [insertTest,insertTest,hf x a t u,hh x a t u]
  have hh := final_mark_avg (tensor (pairLaw ht e p.radius w) (Tests.flat (Aut X))) p.tags he t hn
  simp only [keptAvg,mul_ite,mul_zero,← mul_div_assoc]
  exact congrArg (· / D.sigma n) hh

end LinearCycles.Pieces
end
