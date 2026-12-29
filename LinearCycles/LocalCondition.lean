module

public import LinearCycles.LocalRetention

/-! Conditioning on all local tests increases the mean of any nonnegative observation of at most five independent coordinates by a factor of at most two. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

def Controlled (Q : Law (∀ i, Ω i)) : Prop :=
  ∀ S : Finset ι, S.card ≤ 5 → ∀ f : (∀ i, Ω i) → ℝ,
    (∀ x, 0 ≤ f x) → Depends S f → Q.mean f ≤ 2*(independent P).mean f

def CanImpose (B : (∀ i, Ω i) → Prop) : Prop :=
  ∀ Q : Law (∀ i, Ω i), Controlled P Q → ∃ x, Q.mass x ≠ 0 ∧ B x

theorem trivial_extra : CanImpose P (fun _ => True) := by
  intro Q _
  obtain ⟨x,hx⟩ := positive_atom Q
  exact ⟨x,hx,trivial⟩

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}
namespace Family
variable (F : Family V Ω)

variable (h : F.Bounds P X r o L H) (hl : 0 ≤ L) (hh : L+21 ≤ H)

include h hl hh

theorem local_mean (J : Finset F.Id) {S : Finset ι} (hs : S.card ≤ 5)
    {f : (∀ i, Ω i) → ℝ} (hf : ∀ x, 0 ≤ f x) (hd : Depends S f) :
    (independent P).mean (fun x => if F.safe J x then f x else 0) ≤
      2 * (independent P).mean f * F.success P J := by
  let W := S.image o
  have hw : W.card ≤ 5 := card_image_le.trans hs
  have he : exp (W.card/32) ≤ 2 := by
    have hu : (W.card:ℝ) ≤ 5 := by exact_mod_cast hw
    rw [← neg_neg ((W.card:ℝ)/32),exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [hu,add_one_le_exp (-((W.card:ℝ)/32))]
  have hg : S ⊆ region X r o W := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,Near.of_mem (mem_image_of_mem _ hi)⟩
  refine (F.remote_mean P h (W := W) hf (fun x y _ _ H => hd x y fun i hi => H i (hg hi)) J).trans ?_
  have hh' := F.remote_cost P h hl J (fun K _ i _ _ => F.retention P h hl hh K i) W
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_right he
    (F.success_positive P h hl hh _).le)) (Law.ge_zero _ hf)

theorem conditioned_control :
    Controlled P ((independent P).conditioned (F.safe univ) (F.success_positive P h hl hh _)) := by
  intro S hs f hf hd
  have hp : 0 < (independent P).prob (F.safe univ) := F.success_positive P h hl hh _
  refine le_trans (le_of_eq ((independent P).mean_conditioned _ hp f)) ?_
  rw [div_le_iff₀ hp]
  exact F.local_mean P h hl hh univ hs hf hd

theorem choose_extra {B : (∀ i, Ω i) → Prop} (hb : CanImpose P B) :
    ∃ x, (independent P).mass x ≠ 0 ∧ F.pass x ∧ B x := by
  obtain ⟨x,hx,hb'⟩ := hb _ (F.conditioned_control P h hl hh)
  have hs : F.safe univ x := by
    by_contra hn
    exact hx (by simp [conditioned,hn])
  exact ⟨x,fun he => hx (by simp [conditioned,he]),fun i => hs i (mem_univ _),hb'⟩

end Family

end LinearCycles.Law
end
