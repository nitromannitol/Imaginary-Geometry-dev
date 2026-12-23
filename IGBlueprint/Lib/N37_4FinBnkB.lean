import IGBlueprint.Lib.N37_4FinBnkA
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_1ChainJordan
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N15_5FinWeight
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N37_4FinLawInhE
import IGBlueprint.Lib.N5_4FinLand
import IGBlueprint.Lib.N47_2FinLawDis

/-!
# Node 37.4: the change of the chart in the half-plane

`prefix_through`: a path stopped at a set, before it meets a second one, is an initial part of the path stopped at the second set.
`opening_agr`: for almost every field near the opening, the path which is read in a nest `N` from the field in the coordinates of a launch `χ`
is, after `χ`, an initial part of the path which is read in a nest `N'` around the image (4.1).
`half_ac`: a field with valid heights is absolutely continuous near the opening.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_1 (isClosed_E isCompact_F segment_trace_subset physical_segment_trace_inner closure_inner_subset)

theorem prefix_through {c : Curve} {A B : Set Sph} (hB : IsClosed B) (h : Disjoint (c.through A).trace B) :
    (c.through A).Prefix (c.through B) := by
  have ha := N4_1.firstTime_mem c A
  obtain ⟨hb, hb'⟩ := N5_4Fin.firstTime_hit hB c
  rcases le_or_gt (c.firstTime A) (c.firstTime B) with hab | hab
  · exact StrongMarkov.prefix_part ha hb hab
  · exfalso
    have h1 : c.run (c.firstTime B) ∈ B := hb'.resolve_right (hab.trans_le ha.2).ne
    have h2 : c.run (c.firstTime B) ∈ (c.through A).trace := by
      unfold Curve.through
      rw [N15_1.trace_part c le_rfl ha.1 ha.2]
      exact mem_image_of_mem _ ⟨hb.1, hab.le⟩
    exact disjoint_left.1 h h2 h1

/-- A stopped path has the same start. -/
theorem through_start {c : Curve} {A : Set Sph} : (c.through A).start = c.start := by
  unfold Curve.through
  exact N1_1J.part_start c _ _

section Half

variable {k l r : ℝ} {N N' : Nest} {χ : SphereMap} {β : ℂ → ℝ}

/-- The launch of the transition map. -/
abbrev lch (l r : ℝ) (χ : SphereMap) (β : ℂ → ℝ) : Launch := ⟨Word.adjacent l r, χ, β⟩

theorem not_half_real (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, he⟩
  have : z = (x : ℂ) := OnePoint.coe_injective he
  rw [this] at hz
  exact lt_irrefl _ (show (0 : ℝ) < (x : ℂ).im from hz)

/-- The transition map in the plane. -/
theorem lch_coord (hN : N.valid) (hA : (lch l r χ β).valid N)
    (hm : MapsTo χ (closure (onSphere N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r)) :
    DifferentiableOn ℂ (localCoord χ) (points N.middle.inside) ∧ InjOn (localCoord χ) (points N.middle.inside) ∧
      MapsTo (localCoord χ) (points N.middle.inside) (points N'.inner.inside) ∧ ContinuousOn β (points N.middle.inside) := by
  have hmo : points N.middle.inside ⊆ points N.outer.inside := fun z hz => by
    obtain ⟨w, hw, he⟩ := hN.2.2.2.2.2.2.1 (mem_image_of_mem pt hz)
    rwa [OnePoint.coe_injective he] at hw
  have hin : ∀ z ∈ points N.outer.inside, pt z ∈ closure (onSphere N.outer.inside) := fun z hz => subset_closure (mem_image_of_mem _ hz)
  have hpt : ∀ z ∈ points N.outer.inside, χ (pt z) = pt (localCoord χ z) := fun z hz => N4_1.embed_eq_pt_value hA (hin z hz)
  refine ⟨hA.2.2.2.2.2.2.1.mono hmo, fun z hz w hw he => ?_, fun z hz => ?_, hA.2.2.2.2.2.2.2.1.1.mono hmo⟩
  · have h1 : χ (pt z) = χ (pt w) := by rw [hpt z (hmo hz), hpt w (hmo hw), he]
    exact OnePoint.coe_injective (hA.2.2.2.1 (hin z (hmo hz)) (hin w (hmo hw)) h1)
  · have h1 := hm (hin z (hmo hz))
    have h2 : χ (pt z) ∈ half := hA.2.2.2.2.1 (mem_image_of_mem _ (hmo hz))
    rcases h1 with h1 | ⟨x, -, hx⟩
    · rw [hpt z (hmo hz)] at h1
      obtain ⟨w, hw, he⟩ := h1
      rwa [OnePoint.coe_injective he] at hw
    · exact absurd (hx ▸ h2) (not_half_real x)

/-- The field in the coordinates of the launch, read from the field in the nest around the image. -/
def lread (N N' : Nest) (k : ℝ) (χ : SphereMap) (β : ℂ → ℝ) (f : Fld N'.middle.inside) : Fld N.middle.inside :=
  coordField N.middle.inside (localCoord χ) β (chi k) f

/-- The field in the coordinates of the launch depends on the field in the nest only. -/
theorem lread_restrict (hN : N.valid) (hN' : N'.valid) (hA : (lch l r χ β).valid N)
    (hm : MapsTo χ (closure (onSphere N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r)) (f : HField) :
    lread N N' k χ β (restrictField N'.middle.inside f) = coordField N.middle.inside (localCoord χ) β (chi k) f := by
  obtain ⟨h1, h2, h3, h4⟩ := lch_coord hN hA hm
  have h5 : points N'.inner.inside ⊆ points N'.middle.inside := fun z hz => by
    obtain ⟨w, hw, he⟩ := hN'.2.2.2.1.2.2.1 (mem_image_of_mem pt hz)
    rwa [OnePoint.coe_injective he] at hw
  exact N14_1.coordField_restrict_ambient (N37_3.inside_le_hWin hN'.2.1) (chi k) h1 h2 (h3.mono_right h5) h4 f

/-- The property of the path in the two nests, for the field in the larger one. -/
def AgrOpen (N N' : Nest) (k : ℝ) (χ : SphereMap) (β : ℂ → ℝ) (G : Fld N.middle.inside → Curve) (G' : Fld N'.middle.inside → Curve)
    (f : Fld N'.middle.inside) : Prop :=
  (G (lread N N' k χ β f)).trace ⊆ closure (onSphere N.inner.inside) ∧ ((G (lread N N' k χ β f)).map χ).Prefix (G' f) ∧
    (G' f).trace ⊆ closure (onSphere N'.inner.inside) ∧ (G' f).start = pt 0

/-- The launch of the transition map matches the identity. -/
theorem lch_match (k : ℝ) (hN : N.valid) (hA : (lch l r χ β).valid N)
    (hβ : ∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) :
    (N37_3.idLaunch (Word.adjacent l r)).matchesOn N k (lch l r χ β) := by
  have h0 : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hw0 : (lch l r χ β).wall 0 = 0 := by
    have h1 : χ (realPt 0) = realPt ((lch l r χ β).wall 0) := hA.2.2.2.2.2.2.2.2.2 0 h0
    have h2 : χ (realPt 0) = pt 0 := by
      have : realPt 0 = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
      rw [this]; exact hA.2.1
    rw [h2] at h1
    exact (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h1).symm)
  have hmono := hA.2.2.2.2.2.2.2.2.1
  intro x hx
  have hxf : x ∈ N.outer.flat := Ioo_subset_Icc_self hx
  have hid : (N37_3.idLaunch (Word.adjacent l r)).wall x = x := rfl
  have hiff : (lch l r χ β).wall x = 0 ↔ x = 0 := by
    constructor
    · intro h; exact hmono.injOn hxf h0 (h.trans hw0.symm)
    · rintro rfl; exact hw0
  have hmk : (Word.adjacent l r).marks = {0} := N6_3Nest.adj_marks l r
  refine ⟨?_, ⟨0, tendsto_const_nhds, hβ x hx⟩, fun hxm => ?_⟩
  · show x ∈ (Word.adjacent l r).marks ↔ (lch l r χ β).wall x ∈ (Word.adjacent l r).marks
    rw [hmk, mem_singleton_iff, mem_singleton_iff, hiff]
  · have hx0 : x ≠ 0 := fun h => hxm (by show x ∈ (Word.adjacent l r).marks; rw [hmk]; exact h)
    show (Word.adjacent l r).heights k x = (Word.adjacent l r).heights k ((lch l r χ β).wall x)
    rw [N15_5Fin.heights_adjacent k l r hx0, N15_5Fin.heights_adjacent k l r (mt hiff.1 hx0)]
    have hs : (lch l r χ β).wall x < 0 ↔ x < 0 := by
      conv_lhs => rw [← hw0]
      exact hmono.lt_iff_lt hxf h0
    simp only [hs]

/-- The stopped path of the opening. -/
theorem paired_agr (hk : 0 < k) (hw : (Word.adjacent l r).ready) (hN : N.valid) (hN' : N'.valid) (hA : (lch l r χ β).valid N)
    (hβ : ∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0))
    (hm : MapsTo χ (closure (onSphere N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r))
    {G : Fld N.middle.inside → Curve} {G' : Fld N'.middle.inside → Curve} (hG : atOpening N k (Word.adjacent l r) G)
    (hG' : atOpening N' k (Word.adjacent l r) G') :
    ∀ᵐ x ∂paired k (Word.adjacent l r), AgrOpen N N' k χ β G G' (restrictField N'.middle.inside x.2) := by
  set A := N37_3.idLaunch (Word.adjacent l r) with hAdef
  set B := lch l r χ β with hBdef
  have hAv : A.valid N := N37_3.idLaunch_valid hN hw
  obtain ⟨hE, Go, hGo, a1, a2⟩ := (N4_1Final.n4_1 k hk).1 N A B hN hAv hA (lch_match k hN hA hβ)
  have hgeom : ∀ᵐ x ∂paired k (Word.adjacent l r), x.1.start = pt 0 ∧ x.1.trace ⊆ closure half := N4_1.ae_paired_geom hk hw.1
  have hS : MeasurableSet {κ : Fld N.middle.inside | G κ = Go κ} := measurableSet_eq_fun hG.1 hGo
  have b1 : ∀ᵐ x ∂paired k A.word, A.localField N k x.2 ∈ {κ : Fld N.middle.inside | G κ = Go κ} := by
    filter_upwards [a1.1, hG.2, hgeom] with x c1 c2 c3
    show G _ = Go _
    rw [c1, hAdef, N37_3.localField_id hN, c2, N37_3.segment_id hN _ c3.1 c3.2]
  have b2 : ∀ᵐ x ∂paired k B.word, B.localField N k x.2 ∈ {κ : Fld N.middle.inside | G κ = Go κ} := by
    have hS' : MeasurableSet {z : Curve × Fld N.middle.inside | z.2 ∈ {κ : Fld N.middle.inside | G κ = Go κ}} := measurable_snd hS
    have c1 := (ae_map_iff (N4_1.experiment_aemeasurable hN hAv hk) hS').2 b1
    exact (ae_map_iff (N4_1.experiment_aemeasurable hN hA hk) hS').1 (hE.2.ae_le c1)
  filter_upwards [b2, a2.1, hG'.2, hgeom] with x c1 c2 c3 c4
  have c5 : G (lread N N' k χ β (restrictField N'.middle.inside x.2)) = B.segment N x.1 := by
    rw [lread_restrict hN hN' hA hm]
    exact Eq.trans c1 c2
  unfold AgrOpen
  rw [c5, c3]
  refine ⟨physical_segment_trace_inner hN hA c4.1 c4.2, ?_, N37_3.through_trace_subset hN'.1 c4.1 c4.2, through_start.trans c4.1⟩
  have hsub := closure_inner_subset hN
  have hseg : (x.1.through (χ '' N.inner.edge.trace)).trace ⊆ χ '' closure (onSphere N.inner.inside) := segment_trace_subset hN hA c4.1 c4.2
  have hInv : ∀ y ∈ χ '' closure (onSphere N.inner.inside),
      InverseOn χ (closure (onSphere N.outer.inside)) y ∈ closure (onSphere N.outer.inside) ∧
        χ (InverseOn χ (closure (onSphere N.outer.inside)) y) = y := by
    rintro y ⟨w, hw', rfl⟩
    exact Classical.epsilon_spec (show ∃ z, z ∈ closure (onSphere N.outer.inside) ∧ χ z = χ w from ⟨w, hsub hw', rfl⟩)
  have hmap : (B.segment N x.1).map χ = x.1.through (χ '' N.inner.edge.trace) := by
    show ((x.1.through (χ '' N.inner.edge.trace)).map (InverseOn χ (closure (onSphere N.outer.inside)))).map χ = _
    refine (N17_2Chart.map_map (isCompact_F hN hA) isClosed_closure.isCompact hseg (N4_1.continuousOn_inverseOn hN hA)
      (fun y hy => (hInv y hy).1) hA.2.2.1).trans ?_
    refine (N17_2Chart.map_congr (g := id) hseg fun y hy => (hInv y hy).2).trans ?_
    exact N1_2.map_eq_self (N4_3Rep.hasRep _) fun _ _ => rfl
  rw [hmap]
  refine prefix_through (N37_3.isCompact_trace _).isClosed (disjoint_left.2 fun y hy hy' => ?_)
  obtain ⟨w, hw', rfl⟩ := hseg hy
  rcases hm (hsub hw') with h1 | ⟨t, ht, h1⟩
  · have h2 : χ w ∈ frontier (onSphere N'.inner.inside) := by rw [N4_1.frontier_of_valid hN'.1]; exact Or.inl hy'
    rw [(N4_1.isOpen_onSphere _).frontier_eq] at h2
    exact h2.2 h1
  · rw [← h1] at hy'
    rcases N4_1Chain.real_edge hN'.1 hy' with h | h
    · exact ht.1.ne' h
    · exact ht.2.ne h

/-- The property holds for almost every field near the opening. -/
theorem opening_agr (hk : 0 < k) (hw : (Word.adjacent l r).ready) (hN : N.valid) (hN' : N'.valid) (hA : (lch l r χ β).valid N)
    (hβ : ∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0))
    (hm : MapsTo χ (closure (onSphere N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r))
    {G : Fld N.middle.inside → Curve} {G' : Fld N'.middle.inside → Curve} (hG : atOpening N k (Word.adjacent l r) G)
    (hG' : atOpening N' k (Word.adjacent l r) G') :
    ∀ᵐ κ ∂(paired k (Word.adjacent l r)).map (fun x => restrictField N'.middle.inside x.2), AgrOpen N N' k χ β G G' κ := by
  have hr : Measurable fun f : HField => restrictField N'.middle.inside f := N37_3.measurable_restrict_middle hN'
  have : IsProbabilityMeasure (paired k (Word.adjacent l r)) := N4_1.isProbabilityMeasure_paired hk hw.1
  exact N47_2FinLaw.ae_map_of_ae' (hr.comp measurable_snd).aemeasurable (paired_agr hk hw hN hN' hA hβ hm hG hG')

/-- **A field with valid heights near the opening is absolutely continuous** with respect to the field of the chord. -/
theorem half_ac {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) (hN : N.valid) (hNI : N.outer.flat ⊆ d.I) :
    (gffLaw hWin u).map (fun f => restrictField N.middle.inside f) ≪
      (paired d.k d.word).map (fun x => restrictField N.middle.inside x.2) := by
  have hr : Measurable fun f : HField => restrictField N.middle.inside f := N37_3.measurable_restrict_middle hN
  have hgr := (N37_3Ed.n37_3_of_core N37_3Cy.inherited_core d u hd).1
  have h3 := (hgr.2.2.2 N hN hNI).1.1
  have hm1 : AEMeasurable (fun f : HField => (d.edge (d.version u f) N.inner, restrictField N.middle.inside f)) (gffLaw hWin u) :=
    (N37_3.ME d u N hN hNI hgr).prodMk hr.aemeasurable
  have hm2 : AEMeasurable (fun x : Curve × HField => (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2)) (paired d.k d.word) :=
    (N37_3.MC d.k d.word N hN).prodMk (hr.comp measurable_snd).aemeasurable
  have h5 := h3.map measurable_snd
  unfold RootData.localLaw RootData.reference at h5
  rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm1,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm2] at h5

end Half

end IGBlueprint.Lib.N37_4Fin
