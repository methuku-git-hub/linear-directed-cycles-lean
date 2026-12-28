module

public import LinearCycles.KeptCost

/-! A single law of directions and one largest retained length.
Only the weighted endpoints need to be continuous, including at zero mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {I : Type} [Fintype I] {w : I → ℝ} {len : I → ℕ} {F : I → Kernel V}

structure Chosen (X : Digraph V) (len : I → ℕ) (w : I → ℝ)
    (F : I → Kernel V) (j : I) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  law : ∀ i, Stochastic X (F i)
  mass_pos : 0 < retainedMass (Retain w len) w
  selected : Retain w len j
  last : ∀ i, Retain w len i → len i ≤ len j
  smooth : ∀ a b, X a b → variation (kept (Retain w len) w F) a b ≤ 1/10^4

theorem common_length [Nonempty (Edge X)] (inj : Function.Injective len)
    (hlen : ∀ i, 10^5 < len i)
    (W : (Edge X → ℝ) → I → ℝ) (A : (Edge X → ℝ) → I → Kernel V)
    (hw : ∀ q ∈ domain (Edge X), ∀ i, 0 ≤ W q i)
    (hs : ∀ q ∈ domain (Edge X), ∑ i, W q i = 1)
    (hf : ∀ q ∈ domain (Edge X), ∀ i, Stochastic X (A q i))
    (hc : ∀ i a b, ContinuousOn (fun q => W q i * A q i a b) (domain (Edge X)))
    (ha : ∀ q ∈ domain (Edge X), ∀ i, W q i ≠ 0 → average X q (A q i) ≤ 1/10^6) :
    ∃ q ∈ domain (Edge X), ∃ j, Chosen X len (W q) (A q) j := by
  have hu (q) (hq : q ∈ domain (Edge X)) : average X q (blend (W q) (A q)) ≤ 1/10^6 := by
    refine (blend_cost (A q) (hw q hq) hq).trans ?_
    calc
      _ ≤ ∑ i, W q i * (1/10^6) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hh : W q i = 0
        · simp [hh]
        exact mul_le_mul_of_nonneg_left (ha q hq i hh) (hw q hq i)
      _ = _ := by rw [← Finset.sum_mul,hs q hq,one_mul]
  obtain ⟨q,hq,h⟩ := common_rows X (fun q => blend (W q) (A q))
    (fun a b => continuousOn_finsetSum _ fun i _ => hc i a b)
    hu (show (1:ℝ)/10^6 < 1/10^5 by norm_num)
  have he := kept_mass inj (by decide) hlen (hs q hq)
  norm_num at he
  have hp : 0 < retainedMass (Retain (W q) len) (W q) := by linarith
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨j,_,hj⟩ := exists_max_image univ
    (fun k : Subtype (Retain (W q) len) => len k.val) ⟨i,mem_univ _⟩
  exact ⟨q,hq,j.val,hw q hq,hf q hq,hp,j.property,
    fun k hk => hj ⟨k,hk⟩ (mem_univ _),fun a b hab =>
    kept_smooth inj hlen (hw q hq) (hs q hq) (hf q hq) (h a b hab).le⟩

end LinearCycles.Kernel
end
