module

public import LinearCycles.ArcCosts
public import LinearCycles.FixedCover

/-! The fixed-scale network yields a simple cycle in the original
graph. All probabilistic choices are internal to the proof. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

open Prune
variable {D τ B : ℝ} {K : Kernel V} {T : Triple V} {E : Digraph V} {o : V}
variable {p L : ℝ} {F : ℕ} {H : Record.Decoder V}

theorem Frame.cycle (h : Frame X r K D τ B T E Z) (hn : 0 < Nat.card V)
    (net : Network X r τ B Z (arcWeight T Z o))
    (hc : Region.Counted X r B L Z (arcWeight T Z o) F H)
    (ht : τ ≤ 1/10^15) (hL : 10^18 ≤ L) (hp : 0 < p) (hd : L^3 ≤ p*B)
    (hv : ∀ v, ((around X (100*r) v).card : ℝ) ≤ exp L)
    (hm : ∀ a b, K a b ≤ D⁻¹) (hD : 0 < D) (hs : 4*p*B^2 ≤ D)
    (hr : 1 ≤ r) (hc' : p * (10*r : ℝ)^2 ≤ 1/10^24) :
    ∃ c : Cycle X, p * Nat.card V / 2 ≤ c.length := by
  have b := h.rates o hp hm hD hs
  have he : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact charge_cycle _ _ _ _ net hc hn h.small h.hb hL hp hd hv (h.track_local o)
    (track_repeat _ _ _ _) (h.intensity b) separate_colors
    (h.cost b (by push_cast; linarith) ht hc')

def density (r : ℕ) (L : ℝ) := 1 / ((10*r : ℝ)^2*L^2)

theorem price_values (hr : 1 ≤ r) (hL : 10^18 ≤ L) :
    let D := (10*r : ℝ)^2 * L^10
    let B := (10*r : ℝ)^2 * L^5
    let p := density r L
    0 < D ∧ 0 < B ∧ 0 < p ∧ L^3 ≤ p*B ∧ 4*p*B^2 ≤ D ∧
      p * (10*r : ℝ)^2 ≤ 1/10^24 := by
  dsimp only [density]
  have hl : 0 < L := by linarith
  have hr' : 0 < r := hr
  have hv := pow_le_pow_left₀ (by norm_num) hL 2
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_⟩
  · exact le_of_eq (by field_simp)
  · field_simp
    nlinarith
  field_simp
  linarith

theorem covered_cycle {u : ℕ} (hs : Scale u) (hu : 10^18 ≤ log u)
    (hn : 0 < Nat.card V) (ht : VertexTransitive X) (hp : 0 < τ) (hτ : τ ≤ 1/10^15)
    (h : CoverScale X o u τ) :
    ∃ r, u^12 ≤ r ∧ r < u^60 ∧
      ∃ c : Cycle X, density r (LinearCycles.budget X o u r) * Nat.card V / 2 ≤ c.length := by
  obtain ⟨r,hr,hr',_,hg,hk,hsp,_,hm,_,T,E,Z,hpr,hc,net,hh⟩ := h
  let L := LinearCycles.budget X o u r
  have hL : 10^18 ≤ L := le_trans (by linarith : 10^18 ≤ 20000*log u) (le_max_left _ _)
  have hr₀ := hs.pos.trans_le ((hs.self_le 12 (by decide)).trans hr)
  obtain ⟨hD,hB,hp',hd,hw,hw'⟩ := price_values hr₀ hL
  have h' : Frame X r (uniformBall X o r) ((10*r : ℝ)^2 * L^10) τ
      ((10*r : ℝ)^2 * L^5) T E Z := ⟨ht,hk,hsp,hB,hp,by linarith,hpr,hc⟩
  refine ⟨r,hr,hr',h'.cycle hn net hh hτ hL hp' hd ?_ (fun i j => (hm i j).le) hD hw hr₀ hw'⟩
  intro v
  rw [around,ball_rows (underlying_vt ht) _ v o,card_ball,← log_le_iff_le_exp
    (Nat.cast_pos.mpr (relationBall_card_bounds (undirected X) o _).1)]
  exact (growth_mono _ _ (by omega : 100*r ≤ 20000*r)).trans hg

end LinearCycles.Tests
end
