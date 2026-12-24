import IGBlueprint.Lib.N51_3FinCro
import IGBlueprint.Lib.N11_4SdpDefs
import IGBlueprint.Lib.N6_5FinTilt

/-! # Node 11.4, `PocketStep`: connected sets which cross

`half_sep`: in the closed half plane a closed connected set over a real point separates it from infinity. `half_four`: the same with a real point outside instead of
infinity. `lane_sep`: both in the chart of a lane. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdp
open IGBlueprint.Lib.N36_2Fin (Sv exists_cell)

variable {M S : Set Sph}

theorem im_nonneg {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N6_3Fin.closure_half_coe h

theorem no_pole {A : Set Sph} (hA : pole ∉ A) : A ⊆ range pt := fun p hp => by
  induction p using OnePoint.rec with
  | infty => exact absurd hp hA
  | coe z => exact ⟨z, rfl⟩

theorem half_sep (hM : IsClosed M) (hMc : IsPreconnected M) (hMh : M ⊆ closure half) (hS : IsPreconnected S) (hSh : S ⊆ closure half) (hd : Disjoint S M)
    {a u b : ℝ} (ha : realPt a ∈ M) (hb : realPt b ∈ M) (hau : a < u) (hub : u < b) (hu : realPt u ∈ S) (hp : pole ∈ S) : False := by
  have hMp : pole ∉ M := disjoint_left.1 hd hp
  have conn : ∀ {A : Set Sph}, pole ∉ A → IsPreconnected A → IsPreconnected (pt ⁻¹' A) := fun {A} h1 h2 =>
    h2.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe (no_pole h1)
  have hMk : IsCompact (pt ⁻¹' M) := by
    have h1 : pt '' (pt ⁻¹' M) = M := image_preimage_eq_of_subset (no_pole hMp)
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff).2 ?_
    show IsCompact (pt '' (pt ⁻¹' M))
    rw [h1]; exact hM.isCompact
  -- the component of infinity
  have hcu := exists_cell hM (hSh hu) (disjoint_left.1 hd hu)
  have hcp := exists_cell hM (hSh hp) hMp
  rw [← N51_3Fin.cell_const hM hS hSh hd hu hp] at hcp
  set D := Sv M (realPt u) with hD
  have hDs := hcu.sub
  have hDc : IsPreconnected D := by
    obtain ⟨z, -, e⟩ := hcu.comp
    rw [e]; exact isPreconnected_connectedComponentIn
  have hT : IsPreconnected (insert (realPt u) D) := hDc.subset_closure (subset_insert _ _) (insert_subset hcu.mem_closure subset_closure)
  have hTp : pole ∉ insert (realPt u) D := by
    rintro (h | h)
    · exact OnePoint.coe_ne_infty _ h.symm
    · exact N17_2Comp.pole_not_mem_half (hDs h).1
  obtain ⟨R, hR⟩ := hMk.isBounded.exists_norm_le
  have far : ∃ w : ℂ, pt w ∈ D ∧ R + 1 ≤ ‖w‖ := by
    have hO : IsOpen (pt '' Metric.closedBall (0 : ℂ) (R + 1))ᶜ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    obtain ⟨p, h1, h2⟩ := mem_closure_iff.1 hcp.mem_closure _ hO (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e)
    obtain ⟨w, rfl⟩ := no_pole (fun h => hTp (Or.inr h)) h2
    refine ⟨w, h2, le_of_not_gt fun h => h1 ⟨w, ?_, rfl⟩⟩
    rw [mem_closedBall_zero_iff]; exact h.le
  obtain ⟨w, hw, hw'⟩ := far
  have := N51_3Fin.cross hMk (conn hMp hMc) (fun z hz => im_nonneg (hMh hz)) (a := a) (u := u) (b := b) ha hb hau hub (conn hTp hT)
    (fun z hz => im_nonneg (hz.elim (fun h => h ▸ hSh hu) fun h => subset_closure (hDs h).1)) (Or.inl rfl)
    (disjoint_left.2 fun z hz hz' => hz.elim (fun h => disjoint_left.1 hd hu (show realPt u ∈ M from h ▸ hz')) fun h => (hDs h).2 hz')
    (R := R + 1) (fun z hz => (hR z hz).trans_lt (lt_add_one R)) (w := w) (Or.inr hw)
  exact absurd hw' (not_le.2 this)

/-- The map of the closed half plane which takes the real point `s` to infinity. -/
def toInf (s : ℝ) (p : Sph) : Sph := exchange (SphereRiemann.shiftH (-(s : ℂ)) p)

theorem toInf_real {s x : ℝ} (h : x ≠ s) : toInf s (realPt x) = realPt (-(x - s)⁻¹) := by
  have h1 : SphereRiemann.shiftH (-(s : ℂ)) (realPt x) = realPt (x - s) := by
    show pt ((x : ℂ) + -(s : ℂ)) = pt ((x - s : ℝ) : ℂ)
    congr 1; push_cast; ring
  unfold toInf
  rw [h1]; exact N6_5Fin.sym_exchange.real _ (sub_ne_zero.2 h)

theorem toInf_self (s : ℝ) : toInf s (realPt s) = pole := by
  have h1 : SphereRiemann.shiftH (-(s : ℂ)) (realPt s) = pt 0 := by
    show pt ((s : ℂ) + -(s : ℂ)) = pt 0
    rw [add_neg_cancel]
  unfold toInf
  rw [h1]; exact N15_7.stripChart_exchange.1.2.1

theorem toInf_cont (s : ℝ) : Continuous (toInf s) := N17_2Rev.continuous_exchange.comp (SphereRiemann.shiftH _).continuous

theorem toInf_inj (s : ℝ) : Function.Injective (toInf s) := N7_1C.exchange_injective.comp (SphereRiemann.shiftH _).injective

theorem toInf_half (s : ℝ) : MapsTo (toInf s) (closure half) (closure half) := by
  refine MapsTo.closure ?_ (toInf_cont s)
  rintro _ ⟨z, hz, rfl⟩
  refine N17_2Raw.mapsTo_exchange_half ⟨z + -(s : ℂ), ?_, rfl⟩
  show 0 < (z + -(s : ℂ)).im
  have : 0 < z.im := hz
  simpa using this

theorem half_four (hM : IsClosed M) (hMc : IsPreconnected M) (hMh : M ⊆ closure half) (hS : IsPreconnected S) (hSh : S ⊆ closure half) (hd : Disjoint S M)
    {a u b s : ℝ} (ha : realPt a ∈ M) (hb : realPt b ∈ M) (hau : a < u) (hub : u < b) (hu : realPt u ∈ S) (hs : s < a ∨ b < s) (hp : realPt s ∈ S) : False := by
  have c := toInf_cont s
  have mono : ∀ x y : ℝ, x < y → (s < x ∨ y < s) → -(x - s)⁻¹ < -(y - s)⁻¹ := by
    intro x y hxy h
    rw [neg_lt_neg_iff]
    rcases h with h | h
    · exact inv_strictAnti₀ (by linarith) (by linarith)
    · exact (inv_lt_inv_of_neg (by linarith) (by linarith)).2 (by linarith)
  have na : a ≠ s := by rintro rfl; rcases hs with h | h <;> linarith
  have nu : u ≠ s := by rintro rfl; rcases hs with h | h <;> linarith
  have nb : b ≠ s := by rintro rfl; rcases hs with h | h <;> linarith
  refine half_sep (hM.isCompact.image c).isClosed (hMc.image _ c.continuousOn) ((image_mono hMh).trans (toInf_half s).image_subset)
    (hS.image _ c.continuousOn) ((image_mono hSh).trans (toInf_half s).image_subset) ((disjoint_image_iff (toInf_inj s)).2 hd)
    (toInf_real na ▸ mem_image_of_mem _ ha) (toInf_real nb ▸ mem_image_of_mem _ hb) (mono a u hau ?_) (mono u b hub ?_)
    (toInf_real nu ▸ mem_image_of_mem _ hu) (toInf_self s ▸ mem_image_of_mem _ hp)
  · rcases hs with h | h
    exacts [Or.inl h, Or.inr (hub.trans h)]
  · rcases hs with h | h
    exacts [Or.inl (h.trans hau), Or.inr h]

/-! ### In a lane -/

variable {a : End} {s : Side} {η x : Curve} {t : Side} {φ : SphereMap} {V : Region}

theorem lane_image (L : Lane a s η x t φ V) : φ '' closure half = closure V := by
  have h1 : φ '' half = V := L.chart.1.2.2.1.image_eq
  refine Subset.antisymm ?_ ?_
  · rw [← h1]; exact L.chart.2.image_closure
  · refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn L.chart.2).isClosed
    rw [← h1]; exact image_mono subset_closure

theorem lane_pull (L : Lane a s η x t φ V) (hS : IsPreconnected S) (h : S ⊆ closure V) : IsPreconnected (closure half ∩ φ ⁻¹' S) := by
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hc : Continuous fun p : closure half => φ p := L.chart.2.domRestrict
  have hi : Topology.IsInducing fun p : closure half => φ p := (hc.isClosedEmbedding fun p q e => Subtype.ext (L.inj p.2 q.2 e)).isInducing
  have e1 : (fun p : closure half => φ p) '' ((fun p : closure half => φ p) ⁻¹' S) = S := by
    refine image_preimage_eq_of_subset fun q hq => ?_
    obtain ⟨p, hp, e⟩ := (lane_image L).symm ▸ h hq
    exact ⟨⟨p, hp⟩, e⟩
  have h1 : IsPreconnected ((fun p : closure half => φ p) ⁻¹' S) := hi.isPreconnected_image.1 (e1.symm ▸ hS)
  have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
  convert h2 using 1
  ext p
  exact ⟨fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩⟩

/-- **Connected sets which cross in a lane meet.** On the flank a point of `S` lies between two points of `M`, and `S` goes on to the other end of the lane or to a
point of the flank behind. -/
theorem lane_sep (L : Lane a s η x t φ V) (hM : IsClosed M) (hMc : IsPreconnected M) (hMh : M ⊆ closure V) (hS : IsPreconnected S) (hSh : S ⊆ closure V)
    (hd : Disjoint S M) {r₁ u r₂ : ℝ} (h1 : φ (realPt (t.sign * r₁)) ∈ M) (h2 : φ (realPt (t.sign * r₂)) ∈ M) (hu : φ (realPt (t.sign * u)) ∈ S)
    (h3 : r₁ < u) (h4 : u < r₂) (h : φ pole ∈ S ∨ ∃ v, r₂ < v ∧ φ (realPt (t.sign * v)) ∈ S) : False := by
  have cM : IsClosed (closure half ∩ φ ⁻¹' M) := L.chart.2.preimage_isClosed_of_isClosed isClosed_closure hM
  have pM := lane_pull L hMc hMh
  have pS := lane_pull L hS hSh
  have hd' : Disjoint (closure half ∩ φ ⁻¹' S) (closure half ∩ φ ⁻¹' M) := disjoint_left.2 fun p hp hp' => disjoint_left.1 hd hp.2 hp'.2
  have cl : ∀ r : ℝ, realPt r ∈ closure half := N7_3Fin.realPt_mem
  have ord : ∀ {p q : ℝ}, p < q → (t.sign * p < t.sign * q ∧ t.sign = 1) ∨ (t.sign * q < t.sign * p ∧ t.sign = -1) := fun {p q} hpq => by
    cases t
    · exact Or.inr ⟨by show (-1 : ℝ) * q < -1 * p; linarith, rfl⟩
    · exact Or.inl ⟨by show (1 : ℝ) * p < 1 * q; linarith, rfl⟩
  rcases h with h | ⟨v, hv, h⟩
  · rcases ord h3 with ⟨a1, e⟩ | ⟨a1, e⟩ <;> rcases ord h4 with ⟨a2, e'⟩ | ⟨a2, e'⟩
    · exact half_sep cM pM inter_subset_left pS inter_subset_left hd' ⟨cl _, h1⟩ ⟨cl _, h2⟩ a1 a2 ⟨cl _, hu⟩ ⟨N4_5.pole_mem_closure_half, h⟩
    · linarith
    · linarith
    · exact half_sep cM pM inter_subset_left pS inter_subset_left hd' ⟨cl _, h2⟩ ⟨cl _, h1⟩ a2 a1 ⟨cl _, hu⟩ ⟨N4_5.pole_mem_closure_half, h⟩
  · rcases ord h3 with ⟨a1, e⟩ | ⟨a1, e⟩ <;> rcases ord h4 with ⟨a2, e'⟩ | ⟨a2, e'⟩ <;> rcases ord hv with ⟨a3, e''⟩ | ⟨a3, e''⟩ <;> try linarith
    · exact half_four cM pM inter_subset_left pS inter_subset_left hd' ⟨cl _, h1⟩ ⟨cl _, h2⟩ a1 a2 ⟨cl _, hu⟩ (Or.inr a3) ⟨cl _, h⟩
    · exact half_four cM pM inter_subset_left pS inter_subset_left hd' ⟨cl _, h2⟩ ⟨cl _, h1⟩ a2 a1 ⟨cl _, hu⟩ (Or.inl a3) ⟨cl _, h⟩

end IGBlueprint.Lib.N11_4Ssn
