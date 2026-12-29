module

public import LinearCycles.TourLocation

/-! Choose the geometric constants before the powers, and choose the density last. No graph or scale has been selected at this point. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Geometry Model Restriction Sampling Tests Guards ListChoice
open ListChoice.Lists ListChoice.Scheme ListChoice.Limits ListChoice.RoundData

namespace Selection
variable {α ω t : ℝ} {u C : ℕ}
open Network.PairedTour

def costLimit (A : ℝ) (w : ℕ) := 3 * (2*A + A^2*(1+(w:ℝ)) * correctionFactor (mixedFactor A))

structure Calibration (α ω t : ℝ) (u C : ℕ) where
  A : ℝ
  w : ℕ
  J : ℕ
  K : ℕ
  B₁ : ℕ
  J₀ : ℕ
  d : ℕ
  D₂ : ℕ
  F₀ : ℕ
  a : ℝ
  M : ℝ
  c : ℝ
  pos : 0 < ω
  narrow : ω ≤ 1
  decay : 200*ω ≤ spreadRate α C
  large : 2 ≤ A
  inverse : 1/ω+1 ≤ A
  growth : visitLimit α u ≤ A*ω
  length : ((u^60+3:ℕ):ℝ) ≤ A
  wide : 16*A ≤ w
  base : HighBase A J
  height : 200 + 4*100002*w ≤ K
  slow : 2100 + 1000*K ≤ B₁
  depth : 1000*(B₁+K) < J₀
  powers : Exponents J₀ d D₂ F₀
  slope : 0 < a
  unit : a ≤ 1
  moment : a ≤ momentSlope ω t
  positive : 0 < M
  costs : costLimit A w ≤ M
  product : productFactor A ≤ firstSlope D₂ a * M
  density : 0 < c
  small : c ≤ 1
  limit : c ≤ densityLimit J M

theorem calibrate (ho : 0 < ω) (ho' : ω ≤ 1) (hb : 200*ω ≤ spreadRate α C)
    (hm : 0 < momentSlope ω t) (u : ℕ) : Nonempty (Calibration α ω t u C) := by
  let A := max (max 2 (1/ω+1)) (max (visitLimit α u / ω) ((u^60+3:ℕ):ℝ))
  have ha : 2 ≤ A := le_max_of_le_left (le_max_left _ _)
  obtain ⟨w,hw⟩ := exists_nat_gt (100*(A+1))
  obtain ⟨J,hJ⟩ := (high_base A).exists
  let K := 200 + 4*100002*w
  let B₁ := 2100 + 1000*K
  let J₀ := 10^6 + 1000*(B₁+K)
  let d := 10^4*(B₁+J₀+K+1)+1
  let D₂ := 10^4*d+1
  let F₀ := 10^4*(D₂+1)+1
  have he : Exponents J₀ d D₂ F₀ :=
    ⟨Nat.le_add_right _ _,by unfold d; omega,Nat.lt_succ_self _,Nat.lt_succ_self _⟩
  let a := min 1 (momentSlope ω t)
  have h₁ : 0 < a := lt_min zero_lt_one hm
  let M := max 1 (max (costLimit A w) (productFactor A / firstSlope D₂ a))
  have h₂ : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let c := min 1 (densityLimit J M)
  exact ⟨⟨A,w,J,K,B₁,J₀,d,D₂,F₀,a,M,c,ho,ho',hb,ha,
    le_max_of_le_left (le_max_right _ _),
    (div_le_iff₀ ho).mp (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_right _ _),by linarith only [ha,hw],hJ,le_rfl,le_rfl,
    by unfold J₀; omega,he,h₁,min_le_left _ _,min_le_right _ _,h₂,
    le_max_of_le_right (le_max_left _ _),
    (div_le_iff₀' (firstSlope_pos h₁ _)).mp (le_max_of_le_right (le_max_right _ _)),
    lt_min zero_lt_one (positive_limit J h₂),min_le_left _ _,min_le_right _ _⟩⟩

end Selection

end LinearCycles.Pieces
end
