import IGBlueprint.Lib.N72_9FinTch
import MoT.S12R3

/-!
# 15.B3: a map which is conformal off the interface is a dilation (`21-thin.tex` 303 to 319)

The, word for word. It is stronger than in the plan: the map is only continuous on the closed
half-plane, not a homeomorphism, and may take the value `∞` on the chord. So the chord is removed after the Cayley map `T` of the target
(`coord`), where all values are finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.HydroBdry (T T_image_half T_pt mem_H_ne isRegion_half')
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value)

namespace MoT.S15B3

variable {Φ : SphereMap} {K : Set Sph}

/-- `Φ` read in the plane of the source and in the disk of the target. -/
def coord (Φ : SphereMap) (z : ℂ) : ℂ := value (T (Φ (pt z)))

theorem T_closed {p : Sph} (hp : p ∈ closure half) : T p ∈ pt '' Metric.closedBall (0 : ℂ) 1 := by
  rw [← IGBlueprint.Lib.N72_9FinTch.disc_cl, ← T_image_half, ← T.image_closure]
  exact mem_image_of_mem _ hp

theorem pt_coord (hm : MapsTo Φ (closure half) (closure half)) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    pt (coord Φ z) = T (Φ (pt z)) := by
  obtain ⟨w, -, e⟩ := T_closed (hm (subset_closure (mem_image_of_mem pt hz)))
  exact pt_value (by rw [← e]; exact OnePoint.coe_ne_infty _)

theorem coord_cont (hc : ContinuousOn Φ (closure half)) (hm : MapsTo Φ (closure half) (closure half)) :
    ContinuousOn (coord Φ) IGBlueprint.H := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
  refine (T.continuous.comp_continuousOn (hc.comp OnePoint.continuous_coe.continuousOn fun z hz =>
    subset_closure (mem_image_of_mem pt hz))).congr fun z hz => pt_coord hm hz

/-- Off the closed set `K` the map stays holomorphic in the disk. -/
theorem coord_diff (hK : IsClosed K) (hn : MapsTo Φ (half \ K) half)
    (hd : ∀ z, pt z ∈ half \ K → DifferentiableAt ℂ (localCoord Φ) z) :
    DifferentiableOn ℂ (coord Φ) (IGBlueprint.H \ pt ⁻¹' K) := by
  intro z hz
  have ho : IsOpen (pt ⁻¹' (half \ K)) := (isRegion_half'.1.sdiff hK).preimage OnePoint.continuous_coe
  have hz' : z ∈ pt ⁻¹' (half \ K) := ⟨mem_image_of_mem pt hz.1, hz.2⟩
  have hv : ∀ y ∈ pt ⁻¹' (half \ K), localCoord Φ y ∈ IGBlueprint.H ∧ Φ (pt y) = pt (localCoord Φ y) := fun y hy => by
    obtain ⟨w, hw, e⟩ := hn hy
    have h : localCoord Φ y = w := by show value (Φ (pt y)) = w; rw [← e]; rfl
    exact ⟨h ▸ hw, by rw [h, e]⟩
  have h1 := QuantumZipper.CA.differentiableAt_cayley (mem_H_ne (hv z hz').1)
  refine ((h1.comp z (hd z hz')).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ho.mem_nhds hz'] with y hy
  show value (T (Φ (pt y))) = _
  rw [(hv y hy).2, T_pt (mem_H_ne (hv y hy).1)]; rfl

/-- **The deterministic form**: the closed set `K` is removable, `Φ` is continuous on the closed half-plane, keeps it and its boundary, and is
holomorphic and injective off `K`. Then `Φ` is a conformal bijection of the half-plane, continuous up to the boundary. -/
theorem extended (hK : IsClosed K) (hr : Anc.LocRem IGBlueprint.H (pt ⁻¹' K)) (hc : ContinuousOn Φ (closure half))
    (hm : MapsTo Φ (closure half) (closure half)) (hf : MapsTo Φ (frontier half) (frontier half)) (hn : MapsTo Φ (half \ K) half)
    (hi : InjOn Φ (half \ K)) (hd : ∀ z, pt z ∈ half \ K → DifferentiableAt ℂ (localCoord Φ) z) : Extended Φ half half := by
  have hho : IsOpen half := isRegion_half'.1
  have inj : ∀ {A : Set ℂ} {B : Set Sph}, A ⊆ IGBlueprint.H → MapsTo pt A B → InjOn Φ B → InjOn (coord Φ) A := by
    intro A B hA hB hΦ x hx y hy e
    have := congrArg pt e
    rw [pt_coord hm (hA hx), pt_coord hm (hA hy)] at this
    exact OnePoint.coe_injective (hΦ (hB hx) (hB hy) (T.injective this))
  obtain ⟨h1, h2⟩ := hr _ subset_rfl Lib.N1_1.isOpen_H (coord Φ) (coord_cont hc hm) (coord_diff hK hn hd)
    (inj (B := half \ K) sdiff_subset (fun z hz => ⟨mem_image_of_mem pt hz.1, hz.2⟩) hi)
  -- the image is open in the closed disk, so it is in the open disk
  have h3 : coord Φ '' IGBlueprint.H ⊆ Metric.ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal ?_ (Lib.N3_2.open_upper_image h1 h2)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := T_closed (hm (subset_closure (mem_image_of_mem pt hz)))
    rw [← pt_coord hm hz] at e
    exact OnePoint.coe_injective e ▸ hw
  have hmaps : MapsTo Φ half half := by
    rintro _ ⟨z, hz, rfl⟩
    have h4 : T (Φ (pt z)) ∈ T '' half := by
      rw [T_image_half, ← pt_coord hm hz]
      exact mem_image_of_mem pt (h3 (mem_image_of_mem _ hz))
    exact T.injective.mem_set_image.1 h4
  have hinj : InjOn Φ half := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    exact congrArg pt (h2 hx hy (congrArg (fun p => value (T p)) e))
  -- the image is open, and closed in the half-plane
  have hopen : IsOpen (Φ '' half) := by
    have : T '' (Φ '' half) = pt '' (coord Φ '' IGBlueprint.H) := by
      rw [half, image_image, image_image, image_image]
      exact image_congr fun z hz => (pt_coord hm hz).symm
    rw [← T.isOpen_image, this]
    exact OnePoint.isOpenMap_coe _ (Lib.N3_2.open_upper_image h1 h2)
  have hcl : IsClosed (Φ '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
  have hsub : half ⊆ Φ '' half := by
    refine isRegion_half'.2.isPreconnected.subset_left_of_subset_union hopen hcl.isOpen_compl
      (disjoint_left.2 fun p hp hp' => hp' (image_mono subset_closure hp)) (fun p hp => ?_) ?_
    · by_contra hcon
      rw [mem_union, not_or, notMem_compl_iff] at hcon
      obtain ⟨q, hq, rfl⟩ := hcon.2
      by_cases hqh : q ∈ half
      · exact hcon.1 (mem_image_of_mem _ hqh)
      · have := hf (show q ∈ frontier half by rw [hho.frontier_eq]; exact ⟨hq, hqh⟩)
        rw [hho.frontier_eq] at this
        exact this.2 hp
    · obtain ⟨p, hp⟩ := isRegion_half'.2.nonempty
      exact ⟨Φ p, hmaps hp, mem_image_of_mem _ hp⟩
  refine ⟨⟨isRegion_half', isRegion_half', ⟨hmaps, hinj, hsub⟩, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩
  -- back from the disk
  have hv : ∀ y ∈ IGBlueprint.H, localCoord Φ y = QuantumZipper.CA.cayleyInv (coord Φ y) := fun y hy => by
    obtain ⟨w, hw, e⟩ := hmaps (mem_image_of_mem pt hy)
    have h5 : coord Φ y = QuantumZipper.CA.cayley w := by
      show value (T (Φ (pt y))) = _
      rw [← e, T_pt (mem_H_ne hw)]; rfl
    rw [h5, QuantumZipper.CA.cayleyInv_cayley (mem_H_ne hw)]
    show value (Φ (pt y)) = w
    rw [← e]; rfl
  have hzH : z ∈ IGBlueprint.H := mem_half.1 hz
  have h6 : coord Φ z ≠ 1 := fun h => by
    have := h3 (mem_image_of_mem _ hzH)
    rw [h] at this; simp at this
  refine (DifferentiableAt.comp z (QuantumZipper.CA.differentiableAt_cayleyInv h6)
    ((h1 z hzH).differentiableAt (Lib.N1_1.isOpen_H.mem_nhds hzH))).congr_of_eventuallyEq ?_
  filter_upwards [Lib.N1_1.isOpen_H.mem_nhds hzH] with y hy using hv y hy

/-- A conformal map of the half-plane onto itself, continuous up to the boundary, which fixes `0` and `∞`, is a dilation. -/
theorem dilation_of (h : Extended Φ half half) (h0 : Φ (pt 0) = pt 0) (h1 : Φ pole = pole) :
    ∃ x : ℝ, 0 < x ∧ EqOn Φ (dilation x) (closure half) := by
  have hid : ChordChart id half (pt 0) pole :=
    ⟨⟨⟨isRegion_half', isRegion_half', bijOn_id _, continuousOn_id, fun _ _ _ => differentiableAt_id⟩, continuousOn_id⟩, rfl, rfl⟩
  have hp : pole ∉ half := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
  obtain ⟨a, ha, e⟩ := Lib.N13_1Fin.chord_unique hp ⟨h, h0, h1⟩ hid (fun _ _ h => h) fun _ _ h => h
  exact ⟨a, ha, by rw [Lib.N17_2Chart.dilation_eq]; exact e⟩

/-- **15.B3: a map which is conformal off the interface is a dilation** (`21-thin.tex` 303 to 319). Almost surely for the chord `c`, one bead: a map
`Φ` which is continuous on the closed half-plane, keeps it and its boundary, and is holomorphic and injective off `c` with values in the open
half-plane, is a bijection of the open half-plane; and if it fixes the two marks it is a positive dilation. -/
theorem conformal_off_chord {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, ∀ Φ : SphereMap, ContinuousOn Φ (closure half) → MapsTo Φ (closure half) (closure half) →
      MapsTo Φ (frontier half) (frontier half) → MapsTo Φ (half \ c.trace) half → InjOn Φ (half \ c.trace) →
      (∀ z, pt z ∈ half \ c.trace → DifferentiableAt ℂ (localCoord Φ) z) →
      BijOn Φ half half ∧ (Φ (pt 0) = pt 0 → Φ pole = pole → ∃ x : ℝ, 0 < x ∧ EqOn Φ (dilation x) (closure half)) := by
  filter_upwards [S12R3.chord_removable hk hl hr] with c hc Φ h1 h2 h3 h4 h5 h6
  have h := extended (Lib.N9_8.isClosed_trace c) hc.2 h1 h2 h3 h4 h5 h6
  exact ⟨h.1.2.2.1, dilation_of h⟩

end MoT.S15B3
