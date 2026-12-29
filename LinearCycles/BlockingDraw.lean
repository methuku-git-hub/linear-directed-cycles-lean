module

public import LinearCycles.ChoiceIncidence
public import LinearCycles.BlockingTuples

/-! Each family draws an independent batch. A witness names one outside family per candidate, allowing repeated names. Conditioning on the outside batches restores independence among all candidates of the target. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

variable (P : ∀ i, Law (Ω i)) (B : ∀ i j, Ω j → Ω i → Prop)
    (hB : ∀ i q a, ¬ B i i q a)

def batch (k : ℕ) (i : I) := independent fun _ : Fin k => P i

omit [Fintype I] [DecidableEq I] in
theorem batch_prob (i : I) (F : Fin k → Ω i → Prop) :
    (batch P k i).prob (fun x => ∀ a, F a (x a)) = ∏ a, (P i).prob (F a) := by
  unfold Law.prob Law.mean
  rw [Fintype.prod_sum (fun a z => (P i).mass z * if F a z then 1 else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  change (∏ a, (P i).mass (x a)) * _ = _
  dsimp only
  by_cases h : ∀ a, F a (x a)
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [prod_eq_zero (f := fun a => if F a (x a) then (1:ℝ) else 0) (mem_univ a) (by simp [ha])]

def blocked (i j : I) (u : Fin k → Ω j) (a : Ω i) := ∃ t, B i j (u t) a
def load (k : ℕ) (i j : I) (u : Fin k → Ω j) := (P i).prob (blocked B i j u)
def bad (k : ℕ) (e : I × (Fin k → I)) (x : ∀ i, Fin k → Ω i) :=
  ∀ a, blocked B e.1 (e.2 a) (x (e.2 a)) (x e.1 a)

def scope (e : I × (Fin k → I)) := insert e.1 (sources e.2)

theorem reads_bad (e : I × (Fin k → I)) :
    ReadsOn (batch P k) (scope e) (bad B k e) := by
  intro x y _ _ h
  change (∀ a, blocked B e.1 (e.2 a) (x (e.2 a)) (x e.1 a)) ↔ _
  have he (a : Fin k) : x (e.2 a) = y (e.2 a) :=
    h _ (mem_insert_of_mem ((mem_sources _ _).mpr ⟨a,rfl⟩))
  simp only [bad,h _ (mem_insert_self _ _),he]

include hB
omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem update_blocked (x : ∀ i, Fin k → Ω i) (i j : I) (u : Fin k → Ω i) (v : Ω i) :
    blocked B i j (Function.update x i u j) v ↔ blocked B i j (x j) v := by
  by_cases h : j = i
  · subst j
    simp [blocked,hB]
  rw [Function.update_of_ne h]

theorem bad_prob (i : I) (t : Fin k → I) :
    (independent (batch P k)).prob (bad B k (i,t)) =
      tupleRisk (batch P k) (load P B k i) t := by
  rw [Law.prob,← total_mean _ (univ.erase i)]
  refine Law.congr _ fun x _ => ?_
  rw [restrict_mean _ _ i (by simp)]
  · refine Eq.trans ?_ (batch_prob P i (fun a => blocked B i (t a) (x (t a))))
    refine Law.congr _ fun y _ => ?_
    by_cases he : ∀ a, blocked B i (t a) (x (t a)) (y a) <;>
      simp only [bad,Function.update_self,update_blocked B hB,he,↓reduceIte]
  intro x y h
  have he : x = y := funext fun j => h _ (by simp)
  rw [he]

end LinearCycles.ListChoice
end
