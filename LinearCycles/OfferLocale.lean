module

public import LinearCycles.SecondLocale
public import LinearCycles.TariffLocation

/-! Any offer reserving a site near the root is indexed near the root as well. This covers the event that an eligible cell was offered and the hazards of every tested slot. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Law Region
variable {s}
namespace Network
variable (G : s.Network γ γ₀ τ ξ)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (out : Turn V → Option s.turn.Ω) (allow : ι → Finset (Turn V)) (o : ι → V)
  (ha : ∀ i, (allow i).card ≤ 10^10) (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10)
  (ho : ∀ i, ∀ q ∈ allow i, q.1.2 = o i)
  {x : Draw X s.turn.Ω} (hx : (independent G.law).mass x ≠ 0) (hs : G.retained x out)
  (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size) (hr : ReserveScale s.size)
  {S : Finset V} (hb : Residual (turnCosts a h) S out)

include hs hx ho

theorem offer_window (v : V) :
    (G.secondGuard hr (turnCosts a h) out allow ha hc S hb).withinSites
      (region X (2*s.size^4) o {v}) (s.nearSites v) := by
  intro y _ i w hw hh
  obtain ⟨_,⟨q,hq,hv⟩,_⟩ :=
    (offer_mem out allow (turnCosts a h).H S i w (y i)).mp hh
  cases he : out q with
  | none => simp [marked,he] at hv
  | some z =>
    have hm : w ∈ (turnCosts a h).H z := by simpa [marked,he] using hv
    have hz := hs q z he
    have hp : G.payment (turnCosts a h) x q w ≠ 0 := by
      have hh := (turnCosts a h).covers z w hm
      simpa only [payment,Sampling.load,hz,Paths.extend] using (zero_lt_one.trans_le hh).ne'
    refine mem_filter.mpr ⟨mem_univ _,v,mem_singleton_self _,?_⟩
    rw [← ho i q hq]
    exact ((mem_around.mp hw).trans (reverse_underlying (G.pay_near a h hx hp))).mono (by omega)

theorem offered_local (v : V) (d : ℕ) :
    G.localized v d (G.byOffer out allow v d) Prod.snd (region X (2*s.size^4) o {v}) := by
  rintro ⟨i,k⟩ y _ hh hv
  have he : k.1 ∈ allow i ∧ out k.1 = some k.2.1 := by
    by_contra hn
    exact hh (ite_eq_right hn)
  have hz := hs _ _ he.2
  have hu := G.tails_close hx hz (i := k.2.2.val) hv _ ((ends_pair _ k.1.2).mpr (.inr rfl))
  rw [(active_pair hz).1.2.2.1,ho _ _ he.1] at hu
  exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,v,mem_singleton_self _,hu.mono (by omega)⟩)


end Network
end Selection

end LinearCycles.Pieces
end
