module

public import LinearCycles.Pool
public import LinearCycles.TwoSided

/-! Translate the deterministic shift estimate to the two endpoint
laws. Here M i k is the kernel from position i+k under weighting at i. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Kernel Subdivision DirectedCycles
variable {V : Type} [Fintype V] {X : Digraph V} {K H : Kernel V} {q : Edge X → ℝ}
variable {A : Type} [Fintype A] (P : Law A) (Y : A → ℕ → ℝ)
  {n u k : ℕ}
variable (start : ℕ → A → V) (last : A → V)
  {M : ℕ → ℕ → Kernel V}

def Records (P : Law A) (x y : A → V) (K : Kernel V) :=
  ∀ f : Kernel V, probe K f = P.mean (fun a => f (x a) (y a))

def test (start : ℕ → A → V) (last : A → V) (f : Kernel V) (x : A) (i : ℕ) :=
  f (start i x) (last x)

def AtCut (L : ℕ) (d : ℝ) (K : Kernel V) :=
  ∀ f : Kernel V, Z P Y L d * probe K f = evalTest P Y (test start last f) L d (L+1) 0

open Info

theorem snapshot_records {P : Law A} {O : A → Observation V} {J : Kernel V}
    (h : Snapshot (push P O) J K H) :
    Records P (fun x => (O x).1) (fun x => (O x).2.2) K := by
  intro f
  rw [← transfer P O (fun t => f t.1 t.2.2),Law.mean,Fintype.sum_prod_type,probe]
  simp only [Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [← Finset.sum_mul,h.before,div_mul_eq_mul_div]

theorem eval_pool (h : ∀ i < n, Records (weighted P Y L d i) (start (i+k)) last (M i k))
    (f : Kernel V) :
    probe (pool n (wbar P Y L d) (fun i => M i k)) f =
      evalTest P Y (test start last f) L d n k := by
  rw [probe_pool,evalTest]
  refine sum_congr rfl fun i hi => ?_
  rw [h i (mem_range.mp hi) f,weighted_mean]
  rfl

theorem shift_kernel (ht : VertexTransitive X) (hq : q ∈ domain (Edge X))
    (hd : 0 < d) (hu : n+u = L+1) (hp : 0 < u) (hk : k ≤ u)
    (hK : Sym X K) (hc : AtCut P Y start last L d K)
    (hM : ∀ i < n, Sym X (M i k))
    (h : ∀ i < n, Records (weighted P Y L d i) (start (i+k)) last (M i k)) :
    Z P Y L d * average X q K ≤
      (∑ i ∈ range n, wbar P Y L d i * average X q (M i k)) +
        2 * (u * (3 + P.mean (expense Y L d))) := by
  let D : Kernel V := fun a b => Z P Y L d * K a b
  have hD : Sym X D := fun g x y => congrArg (Z P Y L d * ·) (hK g x y)
  rw [← scalar_cost _ (Z_pos P Y L d).le]
  refine (probe_cost ht hD (pool_sym n (wbar P Y L d) hM) hq ?_).trans
    (add_le_add (pool_cost _ _ (fun i => (wbar_pos _ _ _ _ _).le) hq) le_rfl)
  intro f hf
  rw [abs_sub_comm,eval_pool P Y start last h f,scalar_probe,hc f]
  exact eval_change P Y (test start last f) hd (fun _ _ => hf _ _) hu hk hp

end LinearCycles.Cuts
end
