import IGBlueprint.Lib.N79_1PosStaLaw

/-!
# Step 1a of 79.1: `StartStep`

`chord_side`: the path of the band, for the field of the strip, up to the small crosscut. `startStep`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)
open IGBlueprint.Lib.N79_1Pos (TubeStep FieldStep StartStep Codes Further bandWin stripRead mark mouth near)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {I : AnnularCut} {p : PairParameters} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : N79_1Pos.Tube} {s y : ℝ} {G : ℂ → ℂ} {α : ℂ → ℝ}

theorem ae_chord {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ x ∂paired k w, x.1.run 0 = pt 0 ∧ x.1.trace ⊆ closure half := by
  have hpath : AEMeasurable (fun g => (graphPath k w g, g)) (w.field k) ∧ (w.field k).map (fun g => (graphPath k w g, g)) = paired k w :=
    N14_1.pathOf_graphPath hk.1 hw.1 (N14_1.hasLawOn_id (w.field k))
  rw [← hpath.2]
  refine (ae_map_iff hpath.1 ?_).2 ((ae_graph hk hw).mono fun g hg => hg.2)
  exact (measurableSet_eq_fun ((N1_1.measurable_run 0).comp measurable_fst) measurable_const).inter
    (measurable_fst (N12_1Fin.measurableSet_sub))

theorem spin_near (hs : 0 < s) (h1 : 4 * s < I.modulus) (h2 : 4 * s * (1 + |m j|) < η * I.modulus) {z : ℂ}
    (hz : ‖z‖ ≤ 4) (h0 : 0 ≤ z.im) : spin s (mark I j) z ∈ mouth I m j η := by
  have a1 := (Complex.abs_im_le_norm z).trans hz
  have a2 := (Complex.abs_re_le_norm z).trans hz
  rw [abs_of_nonneg h0] at a1
  refine ⟨?_, ?_⟩
  · show (spin s (mark I j) z).re ∈ Ico 0 I.modulus
    rw [spin_re]
    exact ⟨mul_nonneg hs.le h0, by nlinarith⟩
  · show |(spin s (mark I j) z).im - (mark I j + m j * (spin s (mark I j) z).re)| < η * I.modulus
    rw [spin_re, spin_im, show mark I j - s * z.re - (mark I j + m j * (s * z.im)) = -(s * (z.re + m j * z.im)) by ring, abs_neg, abs_mul,
      abs_of_pos hs]
    have a3 : |z.re + m j * z.im| ≤ 4 + |m j| * 4 := (abs_add_le _ _).trans (add_le_add a2 (by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left a1 (abs_nonneg _)))
    have a4 := mul_le_mul_of_nonneg_left a3 hs.le
    linarith

/-- The path in the band up to the small crosscut, for one chord. -/
theorem path_geom (hT : T.fits p I m η j) (hs : 0 < s) (hG : Flat T.chart s (mark I j) G)
    (hin : ∀ z : ℂ, ‖z‖ ≤ 4 → 0 ≤ z.im → spin s (mark I j) z ∈ mouth I m j η)
    (hB : (flatB T.word G α).valid (semiNest 1)) {L : Curve} (h0 : L.run 0 = pt 0) (hc : L.trace ⊆ closure half) :
    (T.path I m η j L).run 0 = pt (mark I j * Complex.I) ∧
      (T.path I m η j L).through (place s (mark I j) '' Arc) = ((flatB T.word G α).segment (semiNest 1) L).map (place s (mark I j)) := by
  have hf : ContinuousOn T.chart (closure half) := hT.1.1.2
  have hpl : Continuous (place s (mark I j)) := aff_cont (scale_ne hs) _
  have hpi : Function.Injective (place s (mark I j)) := aff_inj (scale_ne hs) _
  have hst : I.start j = pt (mark I j * Complex.I) := by cases j <;> rfl
  have e1 : (L.map T.chart).through (place s (mark I j) '' Arc) = ((flatB T.word G α).segment (semiNest 1) L).map (place s (mark I j)) :=
    launch_through (semiNest_valid one_pos) hB hf (fun q hq => by
      obtain ⟨z, rfl, h1, h2⟩ := outer_closed hq
      show T.chart (pt (G z)) = _
      rw [hG.back z (mem_ball_zero_iff.2 (by linarith)) h2, place_pt]) hpi.injOn h0 hc
  have htr := N5_4.segment_trace_closed (semiNest_valid one_pos) hB h0 hc
  refine ⟨?_, ?_⟩
  · have h1 : (T.path I m η j L).run 0 = (L.map T.chart).run 0 := N1_1J.part_start _ _ _
    have h2 : (L.map T.chart).start = T.chart (L.rep 0) := by
      rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf, N4_3Rep.start_ofRaw]; rfl
    have h3 : L.rep 0 = pt 0 := by
      rw [← h0]; exact (N1_2.run_eq_rep L 0).symm
    have h4 : (L.map T.chart).run 0 = (L.map T.chart).start := rfl
    rw [h1, h4, h2, h3, hT.1.2.1, hst]
  · refine (through_stop (M := (pt '' mouth I m j η)ᶜ) (closed_image hpl) (disjoint_left.2 fun q hq hq' => hq' ?_)).trans e1
    rw [e1, N30_2Trace.trace_map _ hpl] at hq
    obtain ⟨q', h1, rfl⟩ := hq
    obtain ⟨z, rfl, h2, h3⟩ := outer_closed (htr h1)
    exact ⟨spin s (mark I j) z, hin z (by linarith) h3, (place_pt _ _ _).symm⟩

theorem half_mouth {z : ℂ} (hz : z ∈ halfDisk 4) (hs : 0 < s) (hin : ∀ z : ℂ, ‖z‖ ≤ 4 → 0 ≤ z.im → spin s (mark I j) z ∈ mouth I m j η) :
    spin s (mark I j) z ∈ N79_1Pos.band I m j η := by
  have h := hin z (mem_ball_zero_iff.1 hz.2).le (show 0 < z.im from hz.1).le
  exact ⟨⟨by rw [spin_re]; exact mul_pos hs hz.1, h.1.2⟩, h.2⟩

theorem chord_side (hTu : TubeStep) (hFi : FieldStep) (hp : p.good) (hI : I.marked) (hse : I.separated) (hma : I.outer.matched p)
    (hη : 0 < η) (hR : N80_3Fin.RibbonFits I m η) (hT : T.fits p I m η j) {F : Fld (bandWin I m η j) → Curve} (hF : Codes p I m η j T F)
    (hs : 0 < s) (hG : Flat T.chart s (mark I j) G) (hin : ∀ z : ℂ, ‖z‖ ≤ 4 → 0 ≤ z.im → spin s (mark I j) z ∈ mouth I m j η)
    (hα : Lift (ball 0 4) G α) (hα0 : α 0 = 0) (hB : (flatB T.word G α).valid (semiNest 1)) {R : Fld Dw → Curve} (hRm : Measurable R)
    (hr : ∀ᵐ x ∂paired p.q T.word, R ((flatB T.word G α).localField (semiNest 1) p.q x.2) = (flatB T.word G α).segment (semiNest 1) x.1) :
    ∀ᵐ h ∂I.gaussian p, (F (stripRead p I j (bandWin I m η j) h)).run 0 = pt (mark I j * Complex.I) ∧
      (F (stripRead p I j (bandWin I m η j) h)).through (place s (mark I j) '' Arc) =
        (R (bandTo p s (mark I j) (stripRead p I j (bandWin I m η j) h))).map (place s (mark I j)) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hpl : Continuous (place s (mark I j)) := aff_cont (scale_ne hs) _
  have hin4 : ∀ z ∈ halfDisk 4, spin s (mark I j) z ∈ N79_1Pos.band I m j (2 * η) := fun z hz =>
    band_mono (by linarith) hM (half_mouth hz hs hin)
  have hin2 : ∀ z ∈ halfDisk 2, spin s (mark I j) z ∈ N79_1Pos.band I m j (3 / 2 * η) := fun z hz =>
    band_mono (by linarith) hM (half_mouth ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩ hs hin)
  have hbm : Measurable (bandTo p s (mark I j) : Fld (bandWin I m η j) → Fld Dw) :=
    N79Transfer.measurable_pull (spin_diff _ _).differentiableOn (spin_inj hs.ne' _).injOn (by rw [points_band, middle_points]; exact hin2)
      continuousOn_const
  refine N79_1Pos.ae_strip hTu hFi hp hI hse hma hη hR hT (N := {k | (F k).run 0 = pt (mark I j * Complex.I) ∧
    (F k).through (place s (mark I j) '' Arc) = (R (bandTo p s (mark I j) k)).map (place s (mark I j))}) ?_ ?_
  · exact (measurableSet_eq_fun ((N1_1.measurable_run 0).comp hF.1) measurable_const).inter
      (measurableSet_eq_fun ((N37_3.measurable_through (closed_image hpl)).comp hF.1) ((meas_map hpl).comp (hRm.comp hbm)))
  · filter_upwards [hF.2, hr, ae_chord hp.1 hT.2.2.2.1] with x e1 e2 e3
    obtain ⟨g1, g2⟩ := path_geom (α := α) hT hs hG hin hB e3.1 e3.2
    refine ⟨by rw [e1]; exact g1, ?_⟩
    rw [e1, chord_field hT hM hη hs hG hin4 hin2 hα hα0]
    exact g2.trans (congrArg (fun C : Curve => C.map (place s (mark I j))) e2.symm)

end IGBlueprint.Lib.N79_1PosSta
