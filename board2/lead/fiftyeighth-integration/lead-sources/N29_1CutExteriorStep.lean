import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N29_1ExteriorStep

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- The continuous additive correction in an actual reciprocal exterior chart. -/
def cutCorrection (p : Seed) (e : PlaneRay) (s : ℝ) : ℂ → ℝ :=
  fun z => -e.chartTerm p s (localCoord (e.inv s) z)

theorem cutCorrection_continuous {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ) :
    ContinuousOn (cutCorrection p e s) (points punctured) := by
  have hf := (N24_5Ray.atTip_of_generated he s).1
  have hF := isConformalBijection_chart hf
  have hm : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
    rw [PlaneTurn.points_punctured,← exterior_eq hf]
    exact fun w hw => ⟨w,hw,rfl⟩
  have hd : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by
    rw [PlaneTurn.points_punctured]; exact hF.1
  exact ((PlaneTurn.continuousOn_chartTerm hf p).comp hd.continuousOn hm).neg

theorem inward_continuous {e : PlaneRay} (he : e.generated) (s : ℝ) (T : ℝ≥0) :
    ContinuousOn (fun u : ℝ => (e.inward s).W u.toNNReal) (Icc 0 (T : ℝ)) := by
  change ContinuousOn (fun u : ℝ => e.w s-(e.U (s+(u.toNNReal : ℝ))-e.U s)) _
  exact (continuous_const.sub ((((N20_0.continuous_of_generated he).1).comp
    (continuous_const.add (NNReal.continuous_coe.comp continuous_real_toNNReal))).sub continuous_const)).continuousOn

/-- The inverse radial transition maps the punctured disk conformally into the
punctured earlier disk. -/
theorem radialInv_punctured {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ))) :
    DifferentiableOn ℂ (radialInv W T) (points punctured) ∧
      InjOn (radialInv W T) (points punctured) ∧
      MapsTo (radialInv W T) (points punctured) (points punctured) := by
  rw [PlaneTurn.points_punctured]
  refine ⟨(radialInv_differentiableOn hW).mono diff_subset,(RadGen.injOn_radialInv hW).mono diff_subset,?_⟩
  intro w hw
  obtain ⟨a,ha⟩ := (radialInv_spec hW hw.1).1
  refine ⟨?_,?_⟩
  · rw [← ha.1]
    exact ha.2.1 ⟨le_rfl,T.coe_nonneg⟩
  · intro h
    exact hw.2 ((RadGen.injOn_radialInv hW hw.1 (mem_ball_self one_pos)) (h.trans (radialInv_zero hW).symm))

/-- The regular exterior charts at successive deterministic times compose
exactly through the inverse radial transition. -/
theorem cutExteriorField_step {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ) (T : ℝ≥0) (H : PlaneField) :
    let G := radialInv (e.inward s).W T
    let b := fun z => cutCorrection p e (s+T) z-cutCorrection p e s (G z)
    cutExteriorField p e (s+T) H = pullAdd punctured G b (cutExteriorField p e s H) := by
  intro G b
  let t := s+(T : ℝ)
  let f := localCoord (e.inv s)
  let f' := localCoord (e.inv t)
  have hf := (N24_5Ray.atTip_of_generated he s).1
  have hF := isConformalBijection_chart hf
  have hd : DifferentiableOn ℂ f (points punctured) := by rw [PlaneTurn.points_punctured]; exact hF.1
  have hi : InjOn f (points punctured) := by rw [PlaneTurn.points_punctured]; exact hF.2.injOn
  obtain ⟨hGd,hGi,hGm⟩ := radialInv_punctured (inward_continuous he s T)
  have hb : ContinuousOn b (points punctured) := (cutCorrection_continuous he p t).sub
    ((cutCorrection_continuous he p s).comp hGd.continuousOn hGm)
  change pullAdd punctured f' (cutCorrection p e t) H =
    pullAdd punctured G b (pullAdd punctured f (cutCorrection p e s) H)
  rw [N4_6FieldCompose.pullAdd_comp hd hi (fun _ _ => mem_univ _) (cutCorrection_continuous he p s)
    hGd hGi hGm hb]
  apply pullAdd_eqOn _ _ H
  · intro z hz
    rw [PlaneTurn.points_punctured] at hz
    have hstep := ((he t).2.2.2 s (show s ≤ t by dsimp [t]; linarith [T.coe_nonneg])).2.2.2 T le_rfl |>.2.2
    have hh := hstep z (subset_closure hz.1)
    change value (e.inv t (pt z)) = value (e.inv s (pt (G z)))
    rw [hh]
    rfl
  · intro z hz
    change cutCorrection p e t z = cutCorrection p e s (G z)+(cutCorrection p e t z-cutCorrection p e s (G z))
    ring

end IGBlueprint.Lib.N29_1
