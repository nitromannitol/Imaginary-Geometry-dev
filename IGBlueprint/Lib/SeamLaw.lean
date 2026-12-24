import IGBlueprint.Lib.SeamVisit
import IGBlueprint.Lib.N28_1FinGood
import IGBlueprint.Lib.N29_6FinEnds
import IGBlueprint.Lib.N73_1FinKer
import IGBlueprint.Lib.N23_1FinCode
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N20_1RadialConvergence
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.S76QuantumData

/-! The premise on the cone seam for the oriented zipper law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.SeamLaw
open IGBlueprint IGBlueprint.Lib.N24_5 IGBlueprint.Lib.N23_1Fin

section
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable IGBlueprint.Lib.CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem measurable_map_invert : Measurable (fun c : Curve => c.map invert) :=
  (IGBlueprint.Lib.N17_2Chart.continuous_mapCurve
    IGBlueprint.Lib.SphereTopology.continuous_invert).measurable

theorem measurable_curve_rev : Measurable (fun c : Curve => c.rev) :=
  IGBlueprint.Lib.N17_2Rev.continuous_rev.measurable
end

theorem trace_rev_subset (c : Curve) : c.rev.trace ⊆ c.trace := by
  have hmaps : MapsTo (fun s : ℝ => 1 + (0 - 1) * s) unitInterval unitInterval := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont : ContinuousOn (fun s : ℝ => c.run (1 + (0 - 1) * s)) unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run c).comp (by fun_prop) hmaps
  show (Curve.ofFun (fun s : ℝ => c.run (1 + (0 - 1) * s))).trace ⊆ c.run '' unitInterval
  rw [IGBlueprint.Lib.N5_2.trace_ofFun hcont]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hmaps hs, rfl⟩

/-- The nonzero points of the inverted reversed curve of a ray are inverses of its points. -/
theorem inverted_points {a : PlaneRay} (hg : a.generated)
    (ht : Tendsto a.η atTop (Bornology.cobounded ℂ)) :
    (pt ⁻¹' ((a.path.map invert).rev.trace)) \ {0} ⊆
      (fun t => (a.η t)⁻¹) '' {t | a.η t ≠ 0} := by
  rintro z ⟨hz, hz0⟩
  have h1 := trace_rev_subset _ hz
  rw [IGBlueprint.Lib.N7_1C.trace_map _ IGBlueprint.Lib.SphereTopology.continuous_invert] at h1
  obtain ⟨x, hx, hxz⟩ := h1
  rw [IGBlueprint.Lib.N24_5Ray.path_eq_ofRaw hg ht, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw] at hx
  obtain ⟨u, rfl⟩ := hx
  have hz0' : z ≠ 0 := hz0
  have hzp : ∀ w : ℂ, pt w = pt z → w = z := fun w h => OnePoint.coe_injective h
  change invert (IGBlueprint.Lib.N24_5Ray.pathFun a u) = pt z at hxz
  unfold IGBlueprint.Lib.N24_5Ray.pathFun at hxz
  split_ifs at hxz with h0 h1'
  · change (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pt z at hxz
    rw [ite_eq_left rfl] at hxz
    exact absurd hxz.symm (OnePoint.coe_ne_infty z)
  · set w := a.η (Real.log ((u : ℝ) / (1 - (u : ℝ)))) with hw
    change (if w = 0 then pole else pt w⁻¹) = pt z at hxz
    by_cases hw0 : w = 0
    · rw [ite_eq_left hw0] at hxz
      exact absurd hxz.symm (OnePoint.coe_ne_infty z)
    · rw [ite_eq_right hw0] at hxz
      exact ⟨Real.log ((u : ℝ) / (1 - (u : ℝ))), hw0, hzp _ hxz⟩
  · change pt (0 : ℂ) = pt z at hxz
    exact absurd (hzp 0 hxz).symm hz0'

end IGBlueprint.Lib.SeamLaw

namespace IGBlueprint.Lib.N76_5Tail
open IGBlueprint IGBlueprint.Lib.N24_5 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.SeamLaw

/-- **The premise on the cone seam**: the trace of the oriented zipper curve has the shadow
property almost surely. -/
theorem seam_shadow_law (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) :
    ∀ᵐ A ∂(zipperOrientedLaw γ W), SeamShadow (pt ⁻¹' A.trace) := by
  have hq : 0 < γ^2 := pow_pos hγ.1 2
  have hq4 : γ^2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hρ : -2 < W - 2 := by linarith [hW.1]
  set M := wpLaw (γ^2) (W-2) 0 with hM
  have hP : PlaneLaw (γ^2) (W-2) 0 M := IGBlueprint.Lib.N73_1Fin.wp_law 0 hq hρ
  haveI : IsProbabilityMeasure M := hP.1
  have hgood : ∀ᵐ a ∂M, IGBlueprint.Lib.N28_1Fin.GoodPlane a := by
    have h := IGBlueprint.Lib.N28_1Fin.ae_goodPlane (p := ⟨γ^2, W-2, 0⟩) ⟨hq, hρ⟩ hq4
    have e : (⟨γ^2, W-2, 0⟩ : Seed).rayLaw = M := by
      show wpLaw (γ^2) (W-2) (-0 / Real.sqrt (γ^2)) = M
      rw [neg_zero, zero_div]
    rwa [e] at h
  have htend : ∀ᵐ a ∂M, Tendsto (pt ∘ a.η) atTop (𝓝 pole) :=
    (IGBlueprint.Lib.N20_1.n20_1_from_planeLaw _ _ _ hq hρ ⟨M, hP⟩).2
  have hwin := IGBlueprint.Lib.N23_1.ae_ray_window_shadow (μ := 0) (q := γ^2) (ρ := W-2)
    ⟨hq, hq4⟩ hρ hP
  have hray : ∀ᵐ a ∂M, a ∈ Good ∧ a.path = pathM a ∧
      SeamShadow (pt ⁻¹' ((a.path.map invert).rev.trace)) := by
    filter_upwards [hgood, htend, hwin, hP.2.1] with a h1 h2 h3 h4
    have ht := tendsto_cobounded_of_pt h2
    have hreg := mem_regSet h4.1 ht
    refine ⟨⟨hreg.1.1, hreg.1.2, h4.2.1⟩, path_eq_pathM hreg, ?_⟩
    exact IGBlueprint.Lib.N23_1.seamShadow_of_windows h4.1 h4.2.1
      (fun t h => IGBlueprint.Lib.N29_6Fin.repeat_of_collision h1 h) h3 (inverted_points h4.1 ht)
  -- code the rays by a standard Borel space
  set ν := M.map encodeRay with hν
  have hdec : ∀ᵐ a ∂M, decodeRay (encodeRay a) = a := hray.mono fun a h => decode_encode h.1
  have hνM : ν.map decodeRay = M := by
    rw [hν, Measure.map_map measurable_decodeRay measurable_encodeRay]
    exact (Measure.map_congr hdec).trans Measure.map_id
  have hcode : ∀ᵐ c ∂ν, (decodeRay c).path = pathM (decodeRay c) ∧
      SeamShadow (pt ⁻¹' (((decodeRay c).path.map invert).rev.trace)) := by
    have h := hray.mono fun _ h => h.2
    rw [← hνM] at h
    exact ae_of_ae_map measurable_decodeRay.aemeasurable h
  have hpath : ν.map (fun c => pathM (decodeRay c)) = M.map PlaneRay.path := by
    have e1 : ν.map (fun c => pathM (decodeRay c)) = (ν.map decodeRay).map pathM :=
      (Measure.map_map measurable_pathM measurable_decodeRay).symm
    rw [e1, hνM]
    exact (Measure.map_congr (hray.mono fun _ h => h.2.1)).symm
  have h1 : ∀ᵐ C ∂(wpTrace (γ^2) (W-2) 0), SeamShadow (pt ⁻¹' ((C.map invert).rev.trace)) := by
    show ∀ᵐ C ∂(M.map PlaneRay.path), _
    rw [← hpath]
    refine IGBlueprint.Lib.AeFactor.ae_map_of_ae
      (measurable_pathM.comp measurable_decodeRay) (hcode.mono fun c h => ?_)
    show SeamShadow (pt ⁻¹' (((pathM (decodeRay c)).map invert).rev.trace))
    rw [← h.1]
    exact h.2
  haveI : IsFiniteMeasure (wpTrace (γ^2) (W-2) 0) := by
    show IsFiniteMeasure (M.map PlaneRay.path)
    infer_instance
  have h2 : ∀ᵐ B ∂(thinInwardLaw γ W), SeamShadow (pt ⁻¹' (B.rev.trace)) :=
    IGBlueprint.Lib.AeFactor.ae_map_of_ae measurable_map_invert h1
  haveI : IsFiniteMeasure (thinInwardLaw γ W) := by
    unfold thinInwardLaw
    infer_instance
  exact IGBlueprint.Lib.AeFactor.ae_map_of_ae measurable_curve_rev h2

end IGBlueprint.Lib.N76_5Tail
