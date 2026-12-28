module

public import LinearCycles.Draw

/-! Simultaneous estimates of two statistics with a sparse certificate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]
variable [DecidableEq V] {t : ℝ} (s : V → Slot V t)

def tail (L : ℝ) := 4 * exp (-((L/100)^2 / (4*(52*L+13*(L/100)))))

def obs (f : V → Draw V → ℝ) (x : V → Draw V) := ∑ a, f a (x a)
def avg (f : V → Draw V → ℝ) := ∑ a, (s a).law.mean (f a)
def distLaw := independent (Ω := fun _ => Draw V) (fun a => (s a).law)

omit [DecidableEq V] in
theorem obs_depends (I : Finset V) (f : V → Draw V → ℝ)
    (h : ∀ a ∉ I, ∀ x, f a x = 0) :
    Depends (Ω := fun _ => Draw V) I (obs f) := by
  intro x y he
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ I
  · rw [he a ha]
  rw [h a ha,h a ha]

theorem obs_bound (f c : V → Draw V → ℝ) (h : ∀ a x, |f a x| ≤ c a x)
    (hc : ∀ a x, c a x ≤ 13) {L : ℝ} (hL : 0 < L) (hv : avg s c ≤ 2*L) :
    (distLaw s).prob (fun x => L/100 < |obs f x - avg s f|) ≤ tail L / 2 := by
  let P := fun a => (s a).law
  have ho : Oscillates (Ω := fun _ => Draw V) (obs f) c := by
    intro j x b b'
    unfold obs
    rw [← sum_sub_distrib,sum_eq_single_of_mem j (mem_univ j)
      (by intro i _ e; simp [e]),Function.update_self,Function.update_self]
    exact (abs_sub _ _).trans (add_le_add (h _ _) (h _ _))
  have hV : 2*13*∑ a, (P a).mean (c a) ≤ 52*L := by
    change 2*13*avg s c ≤ _
    linarith
  have he : (distLaw s).mean (obs f) = avg s f :=
    sum_mean (Ω := fun _ => Draw V) P f
  rw [← he]
  refine (osc_two_sided (Ω := fun _ => Draw V) P ho hc (by norm_num) hV
    (by positivity) (by positivity)).trans_eq ?_
  unfold tail
  ring

theorem choose_draws (I N M : V → Finset V)
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (I i) (I j))
    (hm : ∀ a i, i ∉ M a → a ∉ I i)
    {L : ℝ} (hL : 0 < L)
    (h₁ : tail L ≤ 1/4)
    (h₂ : ∀ i, (N i).card * tail L ≤ 1/4) (h₃ : ∀ a, (M a).card * tail L ≤ 1/4)
    (f g c : V → V → Draw V → ℝ)
    (hs : ∀ v a, a ∉ I v → ∀ x, f v a x = 0 ∧ g v a x = 0)
    (hb : ∀ v a x, |f v a x| ≤ c v a x ∧ |g v a x| ≤ c v a x ∧ c v a x ≤ 13)
    (hv : ∀ v, avg s (c v) ≤ 2*L) :
    ∃ x : V → Draw V, (∀ a, (s a).law.mass (x a) ≠ 0) ∧
      (∀ v, |obs (f v) x - avg s (f v)| ≤ L/100 ∧ |obs (g v) x - avg s (g v)| ≤ L/100) ∧
      (∑ a, present (x a)) ≤ 2*t*∑ a, (s a).B := by
  let A := fun v x => L/100 < |obs (f v) x - avg s (f v)| ∨
    L/100 < |obs (g v) x - avg s (g v)|
  have he (v) (x y : V → Draw V) (e : Agree (Ω := fun _ => Draw V) (I v) x y) :
      A v x ↔ A v y := by
    unfold A
    rw [obs_depends _ (f v) (fun a ha z => (hs v a ha z).1) x y e,
      obs_depends _ (g v) (fun a ha z => (hs v a ha z).2) x y e]
  have hp (v) : (distLaw s).prob (A v) ≤ tail L := by
    have hd := fun a x => (hb v a x).2.2
    have hf := obs_bound s (f v) (c v) (fun a x => (hb v a x).1) hd hL (hv v)
    have hg := obs_bound s (g v) (c v) (fun a x => (hb v a x).2.1) hd hL (hv v)
    exact ((distLaw s).prob_union _ _).trans ((add_le_add hf hg).trans_eq (by ring))
  let P := fun a => (s a).law
  let F := fun a (x : V → Draw V) => present (x a)
  have hF (i : V) (x : V → Draw V) : 0 ≤ F i x := by unfold F; cases x i <;> norm_num [present]
  obtain ⟨x,hx,ha,hx'⟩ := cost_choice (Ω := fun _ => Draw V) P A I he N hn
    (fun _ => tail L) (fun _ => h₁) (by simpa using h₂) hp F hF (fun i => {i})
    (fun i x y e => congrArg present (e i (mem_singleton_self i))) M
    (fun a i hi => disjoint_singleton_left.mpr (hm a i hi)) (by simpa using h₃)
  refine ⟨x,fun a => ?_,fun v => by simpa [A] using ha v,?_⟩
  · exact fun h => hx (prod_eq_zero (mem_univ a) h)
  have hf' (a : V) : (independent (Ω := fun _ => Draw V) P).mean (F a) = t*(s a).B :=
    (coordinate_mean (Ω := fun _ => Draw V) P a present).trans (use_cost (s a))
  simp_rw [hf'] at hx'
  rwa [← Finset.mul_sum,← mul_assoc] at hx'

end LinearCycles.Record
end
