module

public import LinearCycles.RectangleReads
public import LinearCycles.RootedPairs

/-! Index witness events by a tested list and a rooted arc set. Counting nearby events starts from arcs whose tails lie in the indicated ball. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (a : Slack K Q k)
variable (C : Rules ↥L (fun _ : ↥L => Bool))
  (hread : C.reads id) (hcost : ∀ i, C.expected (bids L hr) i ≤ r⁻¹/10^6)
open Region
variable {Z : Type} [Fintype Z] {J : Z → Finset E} {t : Z → ℝ} {R ℓ : ℝ}
  {u : ℕ} {X : Digraph V}
  (hc : CountData (adjacent src dst) J t d R ℓ)

abbrev tag (src dst : E → V) (J : Z → Finset E) (t : Z → ℝ) (D : ℝ) :=
  {i : Z × Finset E // Witness src dst J t D i.1 i.2}

abbrev alarms (src dst : E → V) (J : Z → Finset E) (t : Z → ℝ)
    (D K : ℝ) (k : ℕ) (m₀ : E → Prop) : Law.Family V (fun _ : ↥L => Bool) where
  Id := tag src dst J t D
  size i := i.val.2.card
  centers i := i.val.2.image src
  bad i := witnessFail C m₀ K k i.val.2

include hc in
theorem CountData.tag_pos (i : tag src dst J t D) : i.val.2.Nonempty := by
  have hh := hc.scale.trans ((hc.floor i.val.1).trans i.property.2.1)
  exact card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) hh))

variable [Fintype V]

def starting (src : E → V) (X : Digraph V) (u : ℕ) (v : V) :=
  univ.filter fun x => src x ∈ around X (100*(2*u)) v

theorem starting_count (hv : ((around X (100*(2*u)) v).card:ℝ) ≤ exp (2*ℓ))
    (hs : ∀ z, (fiber src dst true z).card ≤ d) :
    ((starting src X u v).card:ℝ) ≤ exp (2*ℓ)*d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
  apply real_price (fun x z => src x = z)
  · exact fun _ h => ⟨_,(mem_filter.mp h).2,rfl⟩
  intro z _
  refine Nat.cast_le.mpr ((card_le_card ?_).trans (hs z))
  intro x hx
  simp only [mem_filter] at hx
  exact mem_fiber.mpr hx.2

variable (hv : ∀ v, ((around X (100*(2*u)) v).card:ℝ) ≤ exp (2*ℓ))
  (hf : ∀ z, (fiber src dst true z).card ≤ d)

include hc hv hf in
theorem CountData.count_close (m₀ : E → Prop) (K D : ℝ) (k : ℕ) (v : V) (n : ℕ) :
    let F := alarms C src dst J t D K k m₀
    (((F.close X (2*u) v).filter (fun i => F.size i = n)).card:ℝ) ≤ exp ((9+3*R)*n) := by
  intro F
  let S := (F.close X (2*u) v).filter fun i => F.size i = n
  change (S.card:ℝ) ≤ _
  rw [← card_image_of_injective S (Subtype.val_injective (p := fun i : Z × Finset E =>
    Witness src dst J t D i.1 i.2))]
  apply hc.pairs (adj_symm src dst) (starting_count (hv v) hf)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hl,hn⟩ := mem_filter.mp hj
  change j.val.2.card = n at hn
  obtain ⟨z,hz,he⟩ := (mem_filter.mp hl).2
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨j.property.1,hn,hn ▸ j.property.2.1,x,hx,
    mem_filter.mpr ⟨mem_univ _,mem_around.mpr (reverse_underlying he)⟩⟩

end LinearCycles.Cascade
end
