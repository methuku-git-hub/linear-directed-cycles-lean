module

public import LinearCycles.ObservedInfo

/-! A chain estimate for arbitrary ordered observations. Only the
reference law needs the specified one-step transition identity. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Info
open DirectedCycles Real Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {p q : A → ℝ}

variable {I C : Type} [LinearOrder I] [Fintype C] {P Q : Law A}
  {S : Finset I} {F : I → A → B} {R : I → Law B}

def History (S : Finset I) (F : I → A → B) (i : I) (H : A → ℝ) :=
  ∀ x y, (∀ j ∈ S, j < i → F j x = F j y) → H x = H y

def Transition (Q : Law A) (S : Finset I) (F : I → A → B)
    (w : B → C → ℝ) (U : B → C → B) :=
  ∀ i ∈ S, ∀ H, History S F i H → ∀ g : B → ℝ,
    Q.mean (fun x => H x * g (F i x)) =
      Q.mean (fun x => H x * ∑ c, w (F i x) c * g (U (F i x) c))

variable {w : B → C → ℝ} {U : B → C → B}

omit [Fintype B] in
theorem product_le_one (ht : Transition Q S F w U) (g : I → B → ℝ)
    (hn : ∀ i ∈ S, ∀ b, 0 ≤ g i b)
    (hb : ∀ i ∈ S, ∀ b, ∑ c, w b c * g i (U b c) ≤ 1) (T : Finset I) (hs : T ⊆ S) :
    Q.mean (fun x => ∏ i ∈ T, g i (F i x)) ≤ 1 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    let i := T.max' hne
    have hi := T.max'_mem hne
    have hi' := hs hi
    let H (x : A) := ∏ j ∈ T.erase i, g j (F j x)
    have hH : History S F i H := by
      intro x y he
      apply prod_congr rfl
      intro j hj
      obtain ⟨hnj,hj⟩ := mem_erase.mp hj
      exact congrArg _ (he j (hs hj) (lt_of_le_of_ne (T.le_max' j hj) hnj))
    have hprod (x) : (∏ j ∈ T, g j (F j x)) = H x * g i (F i x) :=
      (prod_erase_mul _ _ hi).symm
    simp_rw [hprod]
    rw [ht i hi' H hH (g i)]
    refine le_trans (Q.mono (g := H) ?_) (ih _ (erase_ssubset hi) ((erase_subset i T).trans hs))
    intro x
    exact mul_le_of_le_one_right (prod_nonneg fun j hj => hn j (hs (mem_of_mem_erase hj)) _)
      (hb i hi' _)

theorem chain_cost (h : AC P.mass Q.mass) (ht : Transition Q S F w U)
    (hc : ∀ i ∈ S, AC (push P (F i)).mass (R i).mass)
    (hb : ∀ i ∈ S, ∀ b, ∑ c, w b c * ((push P (F i)).mass (U b c) / (R i).mass (U b c)) ≤ 1) :
    ∑ i ∈ S, cost (push P (F i)).mass (R i).mass ≤ cost P.mass Q.mass := by
  refine charge_observations h S F R hc ?_
  exact product_le_one ht (fun i a => (push P (F i)).mass a / (R i).mass a)
    (fun _ _ _ => div_nonneg (Law.nonneg _ _) (Law.nonneg _ _)) hb S Subset.rfl

end LinearCycles.Info
end
