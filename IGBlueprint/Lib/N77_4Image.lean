import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.StageLaw

/-! # 77.4, first half: the middle of a model first path is a chart image of a chord

The reference law of a ribbon is the image of a chordal law under a chart which is continuous only
on the closed half plane. Its mass sits on images of chords. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N77_4Image

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.CurveMeas.sph_borel

/-- Almost every path of the model law of the first path is the join of the stubs with the chart
image of a chord from `0` to `∞` in the closed half plane. -/
theorem ae_image (A D : Curve) {chart : SphereMap} (hf : ContinuousOn chart (closure half))
    (h1 : chart (pt 0) = A.finish) (h2 : chart pole = D.start) {q : ℝ} (hq : 0 < q) (C : Set Curve) :
    ∀ᵐ X ∂(((chordal q .bare).map fun c => c.map chart).restrict C).map (fun m => (A.join m).join D),
      ∃ η : Curve, η.start = pt 0 ∧ η.finish = pole ∧ η.trace ⊆ closure half ∧
        X = (A.join (η.map chart)).join D := by
  have hready : Word.bare.ready := N1_3.bare_ready
  have hord : Word.bare.ordered := hready.1
  have : IsProbabilityMeasure (chordal q .bare) := StageLaw.isProbabilityMeasure_chordal hq hord
  set μ := chordal q .bare with hμ
  set F : Curve → Curve := fun c => c.map chart with hF
  set Φ : Curve → Curve := fun m => (A.join m).join D with hΦ
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half := N3_2.ae_trace hq hord
  have hst : ∀ᵐ c ∂μ, c.start = pt 0 := N15_1.ae_start_ready hq hready
  have hfi : ∀ᵐ c ∂μ, c.finish = pole :=
    N15_2.ae_finish_pole hq hord (by change -2 < ∑ i : Fin 0, _; simp) (by change -2 < ∑ i : Fin 0, _; simp)
  have hFm : AEMeasurable F μ := N17_2Chart.aemeasurable_map hK hf htr
  have hΦm : Measurable Φ := CurveMeas.measurable_join.comp
    ((CurveMeas.measurable_join.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  set G : Set Curve := {c | c.trace ⊆ closure half} ∩ {c | c.start = pt 0} ∩ {c | c.finish = pole} with hG
  have hGm : MeasurableSet G :=
    ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.inter
      (N1_1.measurable_start (measurableSet_singleton _))).inter
      (N1_1.measurable_finish (measurableSet_singleton _))
  have hGae : ∀ᵐ c ∂μ, c ∈ G := by
    filter_upwards [htr, hst, hfi] with c a b d using ⟨⟨a, b⟩, d⟩
  have hex : ∀ n : ℕ, ∃ K ⊆ G, IsCompact K ∧ μ (G \ K) < ((n:ℝ≥0∞)+1)⁻¹ := fun n =>
    hGm.exists_isCompact_sdiff_lt (measure_ne_top μ G)
      (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))
  choose K hKG hKc hKμ using hex
  have hUae : ∀ᵐ c ∂μ, c ∈ ⋃ n, K n := by
    have h0 : μ (G \ ⋃ n, K n) = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      have h3 : μ (G \ ⋃ n, K n) ≤ μ (G \ K n) := measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))
      have h4 : ((n:ℝ≥0∞)+1)⁻¹ ≤ (n:ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
      exact lt_irrefl _ (hn.trans_le (h3.trans ((hKμ n).le.trans h4)))
    filter_upwards [hGae, measure_eq_zero_iff_ae_notMem.1 h0] with c a b
    by_contra hc
    exact b ⟨a, hc⟩
  have Fc : ContinuousOn F {c | c.trace ⊆ closure half} := N17_2Chart.continuousOn_map hK hf
  have ends : ∀ c ∈ G, (F c).start = A.finish ∧ (F c).finish = D.start := by
    rintro c ⟨⟨a, b⟩, d⟩
    have e := N17_2Chart.map_eq hK a hf
    refine ⟨?_, ?_⟩
    · show (c.map chart).start = A.finish
      rw [e, N4_3Rep.start_ofRaw, ← h1, ← (show c.start = pt 0 from b)]
      show chart (c.rep 0) = chart (c.run ((0 : unitInterval) : ℝ))
      rw [N17_2Chart.run_coe]
    · show (c.map chart).finish = D.start
      rw [e, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply, ← h2, ← (show c.finish = pole from d)]
      exact congrArg chart (N17_2Chart.run_coe c 1).symm
  set E : Set Curve := {m | m.start = A.finish ∧ m.finish = D.start} with hE
  have Φc : ContinuousOn Φ E := by
    refine Metric.continuousOn_iff.2 fun b hb ε hε => ⟨ε/2, half_pos hε, fun m hm hmb => ?_⟩
    have j1 : A.finish = m.start := hm.1.symm
    have j1' : A.finish = b.start := hb.1.symm
    have f1 : (A.join m).finish = D.start := (N1_1.join_finish A m j1).trans hm.2
    have f1' : (A.join b).finish = D.start := (N1_1.join_finish A b j1').trans hb.2
    have d1 : dist (A.join m) (A.join b) ≤ ε/2 :=
      (CurveMeas.dist_join_le j1 j1').trans (max_le (by rw [dist_self]; exact (half_pos hε).le) hmb.le)
    have d2 : dist (Φ m) (Φ b) ≤ ε/2 :=
      (CurveMeas.dist_join_le f1 f1').trans (max_le d1 (by rw [dist_self]; exact (half_pos hε).le))
    exact d2.trans_lt (half_lt_self hε)
  set S : Set Curve := ⋃ n, Φ '' (F '' K n) with hS
  have hSm : MeasurableSet S := by
    refine MeasurableSet.iUnion fun n => IsCompact.isClosed ?_ |>.measurableSet
    have a : IsCompact (F '' K n) := (hKc n).image_of_continuousOn (Fc.mono fun c hc => (hKG n hc).1.1)
    refine a.image_of_continuousOn (Φc.mono ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact ends c (hKG n hc)
  have key : ∀ᵐ X ∂((μ.map F).restrict C).map Φ, X ∈ S := by
    refine (ae_map_iff hΦm.aemeasurable hSm).2 (ae_restrict_of_ae ?_)
    refine (ae_map_iff hFm (hΦm hSm)).2 ?_
    filter_upwards [hUae] with c hc
    obtain ⟨n, hn⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨n, _, mem_image_of_mem F hn, rfl⟩
  filter_upwards [key] with X hX
  obtain ⟨n, _, ⟨c, hc, rfl⟩, rfl⟩ := mem_iUnion.1 hX
  obtain ⟨⟨a, b⟩, d⟩ := hKG n hc
  exact ⟨c, b, d, a, rfl⟩

end IGBlueprint.Lib.N77_4Image
