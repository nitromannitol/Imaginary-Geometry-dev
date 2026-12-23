import IGBlueprint.Lib.N14_1FinOvlFac

/-!
# Node 14.1, the overlap: the comparison of the two conditional laws

`cmp`: on the curves which miss the middle part of the graph the law given `z` and the law given the graph have the same null
sets. `reg`: the right curve given a graph is a chord in the closed region to the right of the graph. `sep`: the sets of the
steps are closed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj)
open IGBlueprint.Lib.N77_3Fin.Sup (OffS Rel)
open IGBlueprint.Lib.N6_4Fin (trace_map_on cpt_half)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {h : ℝ → ℝ} {M k : ℝ} {z : Curve} {Φ Φ₀ φ : SphereMap} {w : Word}

theorem through_empty (c : Curve) : c.through ∅ = c := by
  show c.part 0 (c.firstTime ∅) = c
  rw [N2_9.firstTime_eq_one (U := ∅) fun u hu => absurd hu (notMem_empty _), N1_1.part_zero_one]

/-- The null sets of a law in a chart. -/
theorem inChart_null (hΦ : ContinuousOn Φ (closure half)) {μ : Measure Curve} (hμ : ∀ᵐ c ∂μ, c.trace ⊆ closure half)
    {A : Set Curve} (hA : MeasurableSet A) : inChart Φ μ A = 0 ↔ ∀ᵐ Y ∂μ, Y.map Φ ∉ A := by
  rw [ae_iff, show inChart Φ μ A = μ.map (fun c => c.map Φ) A from rfl,
    Measure.map_apply_of_aemeasurable (N17_2Chart.aemeasurable_map cpt_half hΦ hμ) hA]
  simp only [not_not]; rfl

theorem continuous_graph (hh : Ang h) : Continuous fun t : ℝ => logPoint ⟨t, h t⟩ := by
  refine N14_1FinTst.continuous_logPoint.comp ?_
  have h1 : (fun t : ℝ => (⟨t, h t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (h t : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [h1]
  exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp hh.cont).mul continuous_const)

theorem mid_compact (hh : Ang h) : IsCompact (mid h M) := by
  have e : mid h M = (fun t : ℝ => logPoint ⟨t, h t⟩) '' Icc (-M) M := by
    ext q
    constructor
    · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
      exact ⟨ζ.re, abs_le.1 h1, by show logPoint ⟨ζ.re, h ζ.re⟩ = _; rw [← h2]⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, h t⟩, ⟨abs_le.2 ht, rfl⟩, rfl⟩
  rw [e]; exact isCompact_Icc.image (continuous_graph hh)

theorem cl_closed (hh : Ang h) : IsClosed (cl h) := by
  have C := cfg_right (gph_lft hh)
  rw [← img_closed hh C]
  exact (cpt_half.image_of_continuousOn C.cont).isClosed

/-- The curves in the image of the half-plane off the gap. -/
theorem meas_gap (F : Fac h M z Φ₀ Φ φ) : MeasurableSet {Y : Curve | Y.trace ⊆ φ '' OffS (Gap Φ₀ h M)} := by
  obtain ⟨a, b, c, -, -, h3, -⟩ := F.gap
  have hc : IsCompact (realPt '' Gap Φ₀ h M) := by
    rw [h3]; exact isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hs : realPt '' Gap Φ₀ h M ⊆ closure half := by rintro _ ⟨x, -, rfl⟩; exact realPt_mem x
  have e : {Y : Curve | Y.trace ⊆ φ '' OffS (Gap Φ₀ h M)} =
      {Y : Curve | Y.trace ⊆ φ '' closure half} ∩ {Y | Disjoint Y.trace (φ '' (realPt '' Gap Φ₀ h M))} := by
    ext Y
    constructor
    · refine fun h1 => ⟨h1.trans (image_mono sdiff_subset), disjoint_left.2 fun q hq h2 => ?_⟩
      obtain ⟨x, hx, rfl⟩ := h1 hq
      obtain ⟨y, hy, e⟩ := h2
      rw [F.emb.inj (hs hy) hx.1 e] at hy
      exact hx.2 hy
    · rintro ⟨h1, h2⟩ q hq
      obtain ⟨x, hx, rfl⟩ := h1 hq
      exact ⟨x, ⟨hx, fun h3 => disjoint_left.1 h2 hq ⟨x, h3, rfl⟩⟩, rfl⟩
  rw [e]
  exact (N10_3Fin.isClosed_sub (cpt_half.image_of_continuousOn F.emb.cont).isClosed).measurableSet.inter
    (N10_3Fin.isOpen_miss (hc.image_of_continuousOn (F.emb.cont.mono hs)).isClosed).measurableSet

/-- **The comparison.** -/
theorem cmp : Cmp := by
  intro k w hk hw z h M hz hp A hA hAF
  rw [lawR_eq, lawR_eq]
  have C := cfg_right hz
  have C₀ := cfg_right (gph_lft hp.ang)
  set Φ := betweenChart z (alongRay .right)
  set Φ₀ := betweenChart (gph h) (alongRay .right)
  obtain ⟨φ, F⟩ := fac hp C₀ C
  obtain ⟨U, hU⟩ := C.strip
  obtain ⟨U₀, hU₀⟩ := C₀.strip
  have t1 := N3_2.ae_trace hk.1 (sw_spec hU C.wall hw).1.1
  have t2 := N3_2.ae_trace hk.1 (sw_spec hU₀ C₀.wall hw).1.1
  rw [inChart_null C.cont t1 hA, inChart_null C₀.cont t2 hA]
  obtain ⟨m, hm, hme⟩ := N7_4Fin.exists_mmap C.cont
  have key : ∀ Y : Curve, Y.trace ⊆ closure half →
      (Y ∈ {Y : Curve | Y.trace ⊆ φ '' OffS (Gap Φ₀ h M)} ∩ m ⁻¹' A ↔ Y.map Φ ∈ A) := by
    intro Y hY
    constructor
    · rintro ⟨-, h1⟩; rw [mem_preimage, hme Y hY] at h1; exact h1
    · intro h1
      refine ⟨fun y hy => ?_, by rw [mem_preimage, hme Y hY]; exact h1⟩
      obtain ⟨h2, h3⟩ := hAF h1
      rw [trace_map_on cpt_half hY C.cont] at h2 h3
      have h4 := h2 ⟨y, hy, rfl⟩
      rw [← img_closed hp.ang C₀] at h4
      obtain ⟨q, hq, e⟩ := h4
      rw [← F.eq q hq] at e
      have e2 := C.inj (F.emb.maps hq) (hY hy) e
      refine ⟨q, ⟨hq, ?_⟩, e2⟩
      rintro ⟨x, hx, rfl⟩
      refine disjoint_left.1 h3 ⟨y, hy, rfl⟩ ?_
      rw [← e2, F.eq _ hq]; exact hx
  have R := F.rel hk hw ∅ isClosed_empty (notMem_empty _) _ ((meas_gap F).inter (hm hA)) fun Y hY => hY.1
  simp only [through_empty] at R
  refine Iff.trans (eventually_congr ?_) (R.symm.trans (eventually_congr ?_))
  · filter_upwards [t1] with Y hY
    exact not_congr (key Y hY).symm
  · filter_upwards [t2] with X hX
    have h1 : (X.map φ).trace ⊆ closure half := by
      rw [trace_map_on cpt_half hX F.emb.cont]; rintro _ ⟨q, hq, rfl⟩; exact F.emb.maps (hX hq)
    have h2 : (X.map φ).map Φ = X.map Φ₀ := by
      rw [N17_2Chart.map_map cpt_half cpt_half hX F.emb.cont F.emb.maps C.cont]
      exact N17_2Chart.map_congr hX F.eq
    rw [key _ h1, h2]

/-- **The right curve given a graph.** -/
theorem reg : Reg := by
  intro k w hk hw h hh
  rw [lawR_eq]
  have C := cfg_right (gph_lft hh)
  set Φ := betweenChart (gph h) (alongRay .right)
  obtain ⟨U, hU⟩ := C.strip
  have hl := (sw_spec hU C.wall hw).1
  have t := N3_2.ae_trace hk.1 hl.1
  have e : {y : Curve | halfChord y ∧ y.trace ⊆ cl h} = {y : Curve | y.start = pt 0} ∩ {y | y.finish = pole} ∩
      ({y | y.trace ⊆ closure half} ∩ {y | y.trace ⊆ cl h}) := by
    ext y; exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.2.1⟩, h.2.2⟩⟩
  have hm : MeasurableSet {y : Curve | halfChord y ∧ y.trace ⊆ cl h} := by
    rw [e]
    exact ((N1_1.measurable_start (measurableSet_singleton _)).inter
      (N1_1.measurable_finish (measurableSet_singleton _))).inter
      ((N10_3Fin.isClosed_sub isClosed_closure).measurableSet.inter (N10_3Fin.isClosed_sub (cl_closed hh)).measurableSet)
  show ∀ᵐ y ∂(chordal k (sw .right w Φ)).map (fun c => c.map Φ), _
  refine (ae_map_iff (N17_2Chart.aemeasurable_map cpt_half C.cont t) hm).2 ?_
  filter_upwards [N10_3Fin.ae_chord hk hl] with c hc
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := hc
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [N6_4Fin.start_map_on h2 C.cont, h0, C.zero]
  · rw [N6_4Fin.finish_map_on h2 C.cont, h1, C.pole]
  · rw [trace_map_on cpt_half h2 C.cont]; rintro _ ⟨q, hq, rfl⟩; exact C.cht.maps (h2 hq)
  · rw [trace_map_on cpt_half h2 C.cont, ← img_closed hh C]; exact image_mono h2

/-- **The sets of the steps.** -/
theorem sep : Sep := by
  intro h p M hh hp hlt
  refine ⟨cl_closed hh, mid_compact hh, disjoint_left.2 ?_⟩
  rintro q hq ⟨ζ, ⟨-, h2⟩, rfl⟩
  rw [gph_trace hp.cont] at hq
  rcases hq with (h3 | h3) | ⟨t, h3⟩
  · exact log_ne.1 h3
  · exact log_ne.2 h3
  · have h4 := congrArg N9_3Fin.lg h3
    simp only at h4
    rw [N9_3Fin.lg_logPoint ⟨(hp.pos t).le, (hp.lt t).le⟩,
      N9_3Fin.lg_logPoint ⟨h2 ▸ (hh.pos _).le, h2 ▸ (hh.lt _).le⟩] at h4
    rw [← h4] at h2
    exact (hlt t).ne h2

end IGBlueprint.Lib.N14_1FinOvl
