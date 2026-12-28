module

public import LinearCycles.SpendHistory

/-! After the tail split, any uniform bound for three independent retained words applies at polynomial cost. No conditioning on either cut or on the intervening length is used. -/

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
open Tests
variable {g g' : Aut X} {S : ℕ} {j' : Fin (a.right+1)}
variable {A : Type} [Fintype A] {P : Law T} {Q : Law A}
    {G : T → List (Letters X p)} {F : A → List (Letters X p)} {K' : Kernel V}
variable {U : V → Finset V} {h₀ : Aut X} {y r' : List (Letters X p)}
variable {D : Model (Letters X p) V}
variable {A₀ : Charge X p} {B₀ : GuessCost X p} {j₀ : Fin (a.right+1)}
variable {f f' : ℝ}
variable {I : Finset ℕ} {v : ℕ → ℝ}

theorem Selected.spend_bill (s : Selected ht e p α ε H C u L b w R)
    (hs : a.short R) (j : Fin (a.right+1)) (hg : g • e = e)
    (hb : (model ht e p w).Before ε S) (hn : n < S)
    (hen : (model ht e p w).Envelope P G I v) (hv : ∀ m ∈ I, 0 ≤ v m)
    (hc : 0 ≤ c) (hB : ∀ h i x r y, 0 ≤ B₀ h i x r y)
    (hh : ∀ i ≤ a.left, ∀ m ∈ I, t^2 ≤ i → m ≤ t → ∀ h,
      triple (model ht e p w) (i+1-m) m (R-j.val-(i+1)) (B₀ h) i ≤ c) :
    bill ht e p w R a j g P G (fun i r y =>
      paidMean ht e (model ht e p w) n t h₀ B₀ i r.length r y) ≤
        8*(R:ℝ)^(C+1)*((∑ m ∈ I, v m)*c) := by
  let D := model ht e p w
  refine s.cut_spend hs j hg (mul_nonneg (sum_nonneg hv) hc)
    (fun i y => P.mean fun r => paidMean ht e D n t h₀ B₀ i (G r).length (G r) y)
    (fun _ _ => P.ge_zero fun _ => paid_nn _ _ _ _ _ _ hB _ _ _ _) ?_
  intro i hi
  exact spend_length hen hv _ (paidMean ht e D n t h₀ B₀ i) (paid_nn _ _ _ _ _ _ hB i)
    (fun m hm => spend_history ht e h₀ hb hn hc (hh i hi m hm))

def noPrior (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (J : p.sizes) (R t : ℕ) : Charge X p := fun i =>
  afterJoin ht e p w J
    (Cuts.missing (tiltedWord ht e p R (powers t) w) (t^25) (t^50) ((t:ℝ)^6) i)

theorem noPrior_nn (J : p.sizes) (i : ℕ) (x r y : List (Letters X p)) :
    0 ≤ noPrior ht e p w J R t i x r y := by
  unfold noPrior afterJoin Cuts.missing
  split_ifs <;> norm_num

theorem Selected.noPrior_bill (s : Selected ht e p α ε H C u L b w R)
    (J : p.sizes) (hp : 0 < J.val) (ht' : 10^24 ≤ (t:ℝ))
    (hs : (powers t).short R) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
    (j : Fin ((powers t).right+1)) (hg : g • e = e)
    (hen : (model ht e p w).Envelope P G I v) (hv : ∀ m ∈ I, 0 ≤ v m)
    (hu : (∑ m ∈ I, v m)*(joinCost p J)^2 ≤ (t:ℝ)) :
    bill ht e p w R (powers t) j g P G (freeMean (model ht e p w) (noPrior ht e p w J R t)) ≤
      2/(t:ℝ)^9 := by
  exact s.splice_mixture J hp ht' hs hl (k := R-j.val)
    (by unfold Window.anchor; omega) (Nat.sub_le _ _) hg hen hv hu

end LinearCycles.Pieces
end
