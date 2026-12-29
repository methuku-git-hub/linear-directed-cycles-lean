module

public import LinearCycles.Serving

/-! Iterate the proposal steps until the strong load is small enough for the final selection. Extra state stores the comparison scores and other invariants. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}
variable {D : Lists I V Ω} {i j : I} {v z : V} {s t : State I V Ω}
    {T : I → V → ℝ} {τ : I → ℝ} {c ε u : ℝ} {g : Gauge V}
variable [Fintype V] (h : Window N p c ε) (ht : D.Pins T N)
  (hs : D.Principal T g N p c ε k s) (hp : Protected T p N k s τ)
  (hk : goal N / 2 ≤ phase N p k)
variable {x : ∀ i, Option (Ω i)} {C : Finset I} {f : ∀ i, Ω i} {H : Finset (I × I)}

variable {R : Type}
def Valid (D : Lists I V Ω) (T : I → V → ℝ) (g : Gauge V) (N : ℕ)
    (p c ε : ℝ) (inv : ℕ → State I V Ω → (I → ℝ) → R → Prop)
    (k : ℕ) (s : State I V Ω) (τ : I → ℝ) (r : R) :=
  D.Principal T g N p c ε k s ∧ Protected T p N k s τ ∧ inv k s τ r

def CanAdvance (D : Lists I V Ω) (T : I → V → ℝ) (g : Gauge V) (N : ℕ)
    (p c ε : ℝ) (inv : ℕ → State I V Ω → (I → ℝ) → R → Prop) :=
  ∀ k, goal N < phase N p k → ∀ s τ r, D.Valid T g N p c ε inv k s τ r →
    ∀ ha : D.Trial s p, ∃ x H f t z, Drawn ha T N τ x H f ∧ D.SmallCharges s T N p x ∧
      D.Removed s t (served x H) f ∧ D.Principal T g N p c ε (k+1) t ∧
      inv (k+1) t (D.update s T (p^4) τ N x) z

include h ht in
theorem select [∀ i, Nonempty (Ω i)] (hN : ChargeScale N) (hd : D.Short N)
    (inv : ℕ → State I V Ω → (I → ℝ) → R → Prop) (r₀ : R)
    (h₀ : D.Principal T g N p c ε 0 s) (he : s.past = ∅) (hr : inv 0 s (fun _ => 0) r₀)
    (hn : D.CanAdvance T g N p c ε inv) : D.solution s := by
  obtain ⟨n,hex,hpre,hbound⟩ := h.clock.first_exit
  let P (k : ℕ) (u : State I V Ω) := ∃ τ r, D.Valid T g N p c ε inv k u τ r
  have hstart : P 0 s := ⟨_,r₀,h₀,start_protected T p N he,hr⟩
  refine D.run_steps (n := n) id P hstart ?_ ?_
  · rintro j hj u ⟨τ,r,hv⟩
    have ha := hv.1.trial h ht hv.2.1 (hbound j hj.le)
    obtain ⟨x,H,f,t,z,hx,hc,hd',ht',hz⟩ := hn j (hpre j hj) u τ r hv ha
    obtain ⟨hstep,hh⟩ := hx.advance ht hv.2.1
      hN hd hc hd'
    exact ⟨t,⟨_,z,ht',hh,hz⟩,hstep⟩
  rintro u ⟨τ,r,hv⟩
  exact (hv.1.finish h ht hv.2.1 (hbound n le_rfl) hd hex).solve h.scale.exit

end Lists

end LinearCycles.ListChoice
end
