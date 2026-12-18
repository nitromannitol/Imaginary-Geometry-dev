import IGBlueprint.Lib.N20_0StationaryLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem measurable_plane_phase_gap (ρ s : ℝ) : Measurable (fun a : PlaneRay => (a.phase ρ s, a.X s)) := by
  have hc : Continuous cis := by unfold cis; fun_prop
  have hU := (measurable_pi_apply s).comp measurable_planeU
  have hX := (measurable_pi_apply s).comp measurable_planeX
  exact (hc.measurable.comp (hU.add ((measurable_const.mul hX).div_const _))).prodMk hX

/-- The phase and separator marginal has the exact independent uniform phase
and normalized gap density specified in the frozen stationary law. -/
theorem entranceRay_phase_gap_law {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal RadTransfer.canonBM0 W)
    {R : EntranceSample → PlaneRay} (hR : Measurable R)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ) (s : ℝ) :
    HasLawOn (((W.prod W).prod circleAngleLaw).map R) (fun a => (a.phase ρ s, a.X s))
      (uniformPhase.prod (gapLaw q ρ μ)) := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let B := W.prod W
  let Q := B.prod circleAngleLaw
  let X (b : CPath × CPath) := entranceGap q ρ μ bilateralNoise b s
  let c (b : CPath × CPath) : AddCircle fullTurn :=
    (phaseIncrement q ρ μ (fun t => bilateralNoise t b) s : ℝ)
  let T (p : EntranceSample) : EntranceSample := (p.1, p.2 + c p.1)
  let V (p : EntranceSample) := (circlePhase p.2, X p.1)
  have hX : Measurable X := (measurable_pi_apply s).comp
    (measurable_entranceGap hρ measurable_bilateralNoise continuous_bilateralNoise)
  have hc : Measurable c := AddCircle.measurable_mk'.comp (measurable_phaseIncrement q ρ μ s)
  have hm : Measurable T := measurable_fst.prodMk (measurable_snd.add (hc.comp measurable_fst))
  have hV : Measurable V := (measurable_circlePhase.comp measurable_snd).prodMk (hX.comp measurable_fst)
  have hphase := measurable_plane_phase_gap ρ s
  refine ⟨hphase.aemeasurable, ?_⟩
  rw [Measure.map_map hphase hR]
  have hEq : (fun a : PlaneRay => (a.phase ρ s,a.X s)) ∘ R =ᵐ[Q] V ∘ T := by
    filter_upwards [he] with p hp
    change ((R p).phase ρ s,(R p).X s) = V (T p)
    rw [hp, rawEntranceRay_phase]
    rfl
  rw [Measure.map_congr hEq, ← Measure.map_map hV hm, map_addCircle_random_shift hc]
  have hgap : B.map X = gapLaw q ρ μ :=
    map_entranceGap_eq_gapLaw hq hρ measurable_bilateralNoise continuous_bilateralNoise
      (isBrownianReal_entranceIncrement hB.toIsPreBrownianReal)
      (fun p => by simp [bilateralNoise, RadTransfer.canonBM0_zero]) s
  change (B.prod circleAngleLaw).map (Prod.swap ∘ Prod.map X circlePhase) = _
  rw [← Measure.map_map measurable_swap (hX.prodMap measurable_circlePhase),
    ← Measure.map_prod_map _ _ hX measurable_circlePhase, hgap, circleAngleLaw_map_phase]
  haveI : IsProbabilityMeasure uniformPhase := circleAngleLaw_map_phase ▸
    (Measure.isProbabilityMeasure_map_iff measurable_circlePhase.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (gapLaw q ρ μ) := (gapLaw_probability hq hρ).1
  exact Measure.prod_swap

end IGBlueprint.Lib.N20_0
