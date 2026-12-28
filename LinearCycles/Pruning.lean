module

public import LinearCycles.Marginals

/-! Pruning by maximizing the mask of cancellations. A canceled pair of
endpoints is never charged for partners already removed as steps. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel.Prune
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K : Kernel V}
  {U : Triple V} {τ : ℝ} {M N : Mask V}

def Invariant (X : Digraph V) (M : Mask V) : Prop :=
  ∀ g : Automorphism X, ∀ a v b, M (g.toEquiv a) (g.toEquiv v) (g.toEquiv b) ↔ M a v b

def available (U : Triple V) (M : Mask V) (a v b : V) : ℝ :=
  if M a v b then 0 else U a v b

def bad (K : Kernel V) (τ : ℝ) (T : Triple V) (a v : V) : Prop :=
  left T a v < (1-τ/2)*K a v ∨ right T a v < (1-τ/2)*K a v

def blocked (K : Kernel V) (τ : ℝ) (T : Triple V) (a v b : V) :=
  bad K τ T a v ∨ bad K τ T v b

def keep (K : Kernel V) (τ : ℝ) (T : Triple V) (a v b : V) : ℝ :=
  if blocked K τ T a v b then 0 else T a v b

def thin (K : Kernel V) (τ : ℝ) (T : Triple V) (a b : V) :=
  outer (keep K τ T) a b < τ^4 * two K a b

def enlarge (K : Kernel V) (τ : ℝ) (U : Triple V) (M : Mask V) (a v b : V) : Prop :=
  M a v b ∨ (thin K τ (available U M) a b ∧ ¬blocked K τ (available U M) a v b)

structure Valid (X : Digraph V) (K : Kernel V) (τ : ℝ) (U : Triple V) (M : Mask V) : Prop where
  inv : Invariant X M
  cap : ∀ a b, outer U a b - outer (available U M) a b ≤ τ^4 * two K a b
  closed : ∀ a v b, M a v b → ∀ w, M a w b ∨ blocked K τ (available U M) a w b

omit [Fintype V] in
theorem avail_sym (hu : Sym3 X U) (hi : Invariant X M) : Sym3 X (available U M) := by
  intro g a v b; simp only [available,hi g,hu g]

theorem bad_sym (hk : Stochastic X K) (hu : Sym3 X U)
    (g : Automorphism X) (a v : V) :
    bad K τ U (g.toEquiv a) (g.toEquiv v) ↔ bad K τ U a v := by
  simp only [bad,hu.left g,hu.right g,hk.inv]

theorem blocked_sym (hk : Stochastic X K) (hu : Sym3 X U) :
    Invariant X (blocked K τ U) := by
  intro g a v b; simp only [blocked,bad_sym hk hu]

theorem keep_sym (hk : Stochastic X K) (hu : Sym3 X U) : Sym3 X (keep K τ U) := by
  intro g a v b; simp only [keep,blocked_sym hk hu g,hu g]

theorem enlarge_sym (hk : Stochastic X K) (hu : Sym3 X U) (hi : Invariant X M) :
    Invariant X (enlarge K τ U M) := by
  have h₂ : Sym X (two K) := (conv_stochastic hk hk).inv
  have ha := avail_sym hu hi
  intro g a v b
  simp only [enlarge,thin,hi g,blocked_sym hk ha g,(keep_sym hk ha).outer g,h₂ g]

omit [Fintype V] in
theorem avail_anti (h₀ : ∀ a v b, 0 ≤ U a v b) (h : M ≤ N) :
    available U N ≤ available U M := by
  intro a v b
  by_cases e : M a v b
  · simp [available,e,h a v b e]
  by_cases e' : N a v b <;> simp [available,e,e',h₀]

theorem blocked_mono {T T' : Triple V} (h : T' ≤ T) :
    blocked K τ T ≤ blocked K τ T' := by
  have aux : bad K τ T ≤ bad K τ T' := by
    intro a v h₁
    rcases h₁ with hl | hr
    · exact Or.inl ((sum_le_sum fun b _ => h a v b).trans_lt hl)
    exact Or.inr ((sum_le_sum fun b _ => h b a v).trans_lt hr)
  exact fun a v b e => Or.imp (aux _ _) (aux _ _) e

theorem enlarged (K : Kernel V) (τ : ℝ) (U : Triple V) (M : Mask V) :
    M ≤ enlarge K τ U M := fun _ _ _ => Or.inl

theorem valid_enlarge (hk : Stochastic X K) (hu : Sym3 X U)
    (h₀ : ∀ a v b, 0 ≤ U a v b) (h : Valid X K τ U M) :
    Valid X K τ U (enlarge K τ U M) := by
  have hb : blocked K τ (available U M) ≤ blocked K τ (available U (enlarge K τ U M)) :=
    blocked_mono (avail_anti h₀ (enlarged _ _ _ _))
  refine ⟨enlarge_sym hk hu h.inv,?_,?_⟩
  · intro a b
    by_cases he : ∃ v, M a v b
    · obtain ⟨v,hv⟩ := he
      have hh : outer (available U (enlarge K τ U M)) a b = outer (available U M) a b := by
        apply sum_congr rfl
        intro w _
        rcases h.closed a v b hv w with hm | hm
        · simp [available,enlarge,hm]
        simp only [enlarge,not_true_eq_false,hm,and_false,or_false,available]
      rw [hh]; exact h.cap a b
    push Not at he
    by_cases ht : thin K τ (available U M) a b
    · refine le_trans ?_ (le_of_lt ht)
      unfold outer
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro v _
      by_cases hb' : blocked K τ (available U M) a v b <;>
        simp only [keep,available,enlarge,he,ht,hb',not_true_eq_false,not_false_eq_true,
          and_true,and_false,false_or,ite_true,ite_false,sub_zero,sub_self,le_refl]
    have hh : outer (available U (enlarge K τ U M)) a b = outer (available U M) a b := by
      simp only [outer,available,enlarge,ht,false_and,or_false]
    rw [hh]; exact h.cap a b
  intro a v b hv w
  rcases hv with hv | ⟨ht,_⟩
  · exact Or.imp (enlarged _ _ _ _ a w b) (hb a w b) (h.closed a v b hv w)
  by_cases he : blocked K τ (available U M) a w b
  · exact Or.inr (hb _ _ _ he)
  exact Or.inl (Or.inr ⟨ht,he⟩)



theorem stable (hk : Stochastic X K) (hu : Sym3 X U)
    (h₀ : ∀ a v b, 0 ≤ U a v b) (τ : ℝ) :
    ∃ M : Mask V, Valid X K τ U M ∧ ∀ a b,
      outer (keep K τ (available U M)) a b = 0 ∨
      τ^4 * two K a b ≤ outer (keep K τ (available U M)) a b := by
  let s : Set (Mask V) := {M | Valid X K τ U M}
  have hn : s.Nonempty := by
    refine ⟨fun _ _ _ => False,fun _ _ _ _ => Iff.rfl,?_,by simp⟩
    intro a b
    have h₂ : 0 ≤ two K a b := (conv_stochastic hk hk).nonneg a b
    simpa [outer,available] using mul_nonneg (show 0 ≤ τ^4 by positivity) h₂
  obtain ⟨M,hM,hm⟩ := (Set.toFinite s).exists_maximal hn
  have h' : enlarge K τ U M ≤ M :=
    hm (valid_enlarge hk hu h₀ hM) (enlarged K τ U M)
  refine ⟨M,hM,?_⟩
  intro a b
  by_cases h : thin K τ (available U M) a b
  · left
    apply sum_eq_zero
    intro v _
    by_cases he : blocked K τ (available U M) a v b
    · exact ite_eq_left he
    have he' := h' a v b (Or.inr ⟨h,he⟩)
    rw [keep,ite_eq_right he,available,ite_eq_left he']
  exact Or.inr (le_of_not_gt h)
end LinearCycles.Kernel.Prune
end
