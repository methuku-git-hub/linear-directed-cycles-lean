module

public import LinearCycles.SharedDraw
public import LinearCycles.SeedTraffic

/-! Two turns on three distinct arcs. Both use the actual choice on their common arc, and each has its own independent seed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {f g : A → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V} {e h k : Arc V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)

def beforeJoin (J : Arc V → V → ℝ) (T : Triple V) (f : A → ℝ) (e : Arc V) (v : V) :=
  ∑ u, J e u * bridgeCost P T f u e.2 v

def afterJoin (J : Arc V → V → ℝ) (T : Triple V) (g : A → ℝ) (h k : Arc V) (v : V) :=
  ∑ w, J k w * bridgeCost P T g v h.2 w

theorem arrive_mean (T : Triple V) (f : A → ℝ) (e h : Arc V) (y : Choice X) :
    (arcLaw X a e).mean (fun x => (seedLaw P).mean (fun z =>
        Paths.extend f (pick T (e,h) x y z))) =
      if ∃ d, color X d h y then 2*p * beforeJoin P J T f e (endpoint h y) else 0 := by
  simp_rw [pick_mean]
  by_cases hy : ∃ d, color X d h y
  · simp only [weigh,ite_eq_left hy]
    simpa only [Law.mean_const,beforeJoin] using active_mean X a e
      (fun u _ => bridgeCost P T f u e.2 (endpoint h y))
  simp [weigh,hy]

theorem depart_mean (T : Triple V) (g : A → ℝ) (h k : Arc V) (y : Choice X) :
    (arcLaw X a k).mean (fun x => (seedLaw P).mean (fun z =>
        Paths.extend g (pick T (h,k) y x z))) =
      if ∃ d, color X d h y then 2*p * afterJoin P J T g h k (endpoint h y) else 0 := by
  simp_rw [pick_mean]
  exact second_mean X a (h,k) (fun v w _ => bridgeCost P T g v h.2 w) y

def pairedLabel (J : Arc V → V → ℝ) (T : Triple V) (f g : A → ℝ) (e h k : Arc V) :=
  ∑ v, J h v * (beforeJoin P J T f e v * afterJoin P J T g h k v)

theorem shared_label (T : Triple V) (f g : A → ℝ)
    (he : e ≠ h) (hk : h ≠ k) (hd : e ≠ k) :
    (independent (sample P a)).mean (fun x =>
      Paths.extend f (pick T (e,h) (choices x e) (choices x h) (seeds x (e,h))) *
      Paths.extend g (pick T (h,k) (choices x h) (choices x k) (seeds x (h,k)))) =
    8*p^3 * pairedLabel P J T f g e h k := by
  have hh := shared_draw (sample P a) (.inl h) (.inl e) (.inr (e,h)) (.inl k) (.inr (h,k))
    (by simp [he.symm,hk]) (by simp) (by simp) (by simp [he.symm,hd.symm])
    (fun y x z => Paths.extend f (pick T (e,h) x y z))
    (fun y x z => Paths.extend g (pick T (h,k) y x z))
  refine hh.trans ?_
  change (arcLaw X a h).mean (fun y =>
    (arcLaw X a e).mean (fun x => (seedLaw P).mean (fun z => Paths.extend f (pick T (e,h) x y z))) *
    (arcLaw X a k).mean (fun x => (seedLaw P).mean (fun z => Paths.extend g (pick T (h,k) y x z)))) = _
  simp_rw [arrive_mean,depart_mean]
  let F (v : V) := 2*p * beforeJoin P J T f e v * (2*p * afterJoin P J T g h k v)
  have hb := active_mean X a h (fun v _ => F v)
  refine Eq.trans (Law.congr _ ?_) (hb.trans ?_)
  · intro y _
    dsimp only [F]
    split <;> simp
  simp only [mean_const,pairedLabel,F,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end LinearCycles.Sampling
end
