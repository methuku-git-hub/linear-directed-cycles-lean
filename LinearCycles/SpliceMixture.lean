module

public import LinearCycles.CutEnvelope

/-! The intervening word can have arbitrary length and can carry additional randomness. Its distribution is compared before any conditioning on length. -/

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
variable {g : Aut X} {U : Finset ℕ} {P : Law T} {G : T → List (Letters X p)} {v : ℕ → ℝ}

omit [Fintype V] in
theorem exchange_kept {A : Type} [Fintype A] (D : Model A V) (n m : ℕ)
    (F : List A → List A → ℝ) :
    D.keptAvg n (fun x => D.keptAvg m (F x)) =
      D.keptAvg m (fun y => D.keptAvg n (fun x => F x y)) := by
  rw [kept_pair,kept_pair,mul_comm (D.sigma n)]
  unfold avg Law.mean
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
  ring

def joinFailure (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (R t k : ℕ) (g : Aut X) (i : ℕ) (z : Word X p R)
    (m : ℕ) (r : List (Letters X p)) :=
  let D := model ht e p w
  let F := Cuts.missing (tiltedWord ht e p R (powers t) w) (t^25) (t^50) ((t:ℝ)^6) i
  let y := turn (rotate g) (part (List.ofFn z) (i+1) k)
  if m ≤ i+1 then D.keptAvg (i+1-m) (fun x => afterJoin ht e p w J F x r y)
  else 0

variable (J : p.sizes)
theorem envelope_splice (hen : (model ht e p w).Envelope P G U v)
    (g : Aut X) (i t k : ℕ) (z : Word X p R) :
    P.mean (fun r => joinFailure ht e p w J R t k g i z (G r).length (G r)) ≤
      ∑ m ∈ U, v m * spliceRisk ht e p w J R t k m g i z := by
  let D := model ht e p w
  have hn (m : ℕ) (r : List (Letters X p)) : 0 ≤ joinFailure ht e p w J R t k g i z m r := by
    unfold joinFailure
    dsimp only
    split
    · apply kept_nn
      intro _
      unfold afterJoin Cuts.missing
      split_ifs <;> norm_num
    exact le_rfl
  refine (hen.read _ hn).trans_eq (sum_congr rfl fun m _ => congrArg (v m * ·) ?_)
  change D.keptAvg m (fun r => joinFailure ht e p w J R t k g i z m r) = _
  by_cases hm : m ≤ i+1
  · simp only [joinFailure,spliceRisk,ite_eq_left hm]
    exact exchange_kept D m (i+1-m) (fun r x => afterJoin ht e p w J
      (Cuts.missing (tiltedWord ht e p R (powers t) w) (t^25) (t^50) ((t:ℝ)^6) i)
      x r (turn (rotate g) (part (List.ofFn z) (i+1) k)))
  simp only [joinFailure,spliceRisk,ite_eq_right hm,keptAvg,mul_zero,avg_const,zero_div]

theorem Selected.splice_mixture (s : Selected ht e p α ε H C u L b w R)
    (hp : 0 < J.val) (ht' : 10^24 ≤ (t:ℝ))
    (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (hk : (powers t).anchor R ≤ k) (hk' : k ≤ R) (hg : g • e = e)
    (hen : (model ht e p w).Envelope P G U v) (hv : ∀ m ∈ U, 0 ≤ v m)
    (hu : (∑ m ∈ U, v m)*(joinCost p J)^2 ≤ (t:ℝ)) :
    (cutLaw ht e p R (powers t) w).mean (fun z => P.mean (fun r =>
      joinFailure ht e p w J R t k g z.1.val z.2 (G r).length (G r))) ≤ 2/(t:ℝ)^9 :=
  le_trans (Law.mono _ fun z => envelope_splice J hen g z.1.val t k z.2)
    (s.splice_sum J hp ht' hs hl hk hk' hg hv hu)

end LinearCycles.Pieces
end
