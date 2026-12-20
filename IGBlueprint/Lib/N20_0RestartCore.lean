import IGBlueprint.Lib.N20_0Solver
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N20_0RecordMeas

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS OneLaw RMk RadTransfer

/-- Independence of the reciprocal Brownian innovation at a possibly random
cut, combined with the integrated gap equation valid at that cut, supplies
the conditional radial law of the actual inward continuation. -/
theorem planeRestart_of_independent_noise {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {R : Ω → PlaneRay} (hR : Measurable R) (hc : ∀ ω, R ω ∈ planeCont)
    (hg : ∀ᵐ ω ∂Q, (R ω).generated)
    {τ : PlaneRay → ℝ} (hτ : Measurable τ) {H : Ω → CPath}
    (hH : Measurable H) (hB : IsBrownianReal canonBM0 (Q.map H))
    (hi : IndepFun (fun ω => (R ω).record ρ (τ (R ω))) H Q)
    (hs : ∀ᵐ ω ∂Q, ((R ω).inward (τ (R ω))).solves q (-μ)
      ((R ω).initial ρ (τ (R ω))) (fun t => canonBM0 t (H ω))) :
    PlaneRestart q ρ μ (Q.map R) τ := by
  let F (a : PlaneRay) := a.record ρ (τ a)
  let G (a : PlaneRay) := a.inward (τ a)
  let ξ := F ∘ R
  let Z (ω : Ω) := (planeMarks (ξ ω)).2
  let W := Q.map H
  haveI : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  have hξ : Measurable ξ := measurable_record_of_cont hR hc (hτ.comp hR) ρ
  have hG : Measurable (G ∘ R) := measurable_inward_of_cont hR hc (hτ.comp hR)
  have hZm : Measurable Z := (measurable_snd.comp measurable_planeMarks).comp hξ
  have hZi : IndepFun Z H Q := hi.comp (measurable_snd.comp measurable_planeMarks) measurable_id
  have hLegal : ∀ᵐ ω ∂Q, ξ ω ∈ legalPlaneRecord ρ := hg.mono fun ω hw => record_legalPlaneRecord hw ρ (τ (R ω))
  have hZ : ∀ᵐ ω ∂Q, Z ω ∈ Icc 0 (2 * π) := hLegal.mono fun _ hw => hw.2
  have hfin := ae_canonicalGapEvent_indep (μ := -μ) hq hρ hZm hH hZi hZ hB
  have he : G ∘ R =ᵐ[Q] fun ω => planeSolver q ρ μ (ξ ω, H ω) := by
    filter_upwards [hfin, hs] with ω hf hsolve
    change (R ω).inward (τ (R ω)) = planeSolver q ρ μ (ξ ω, H ω)
    have hz : planeMarks (ξ ω) = ((R ω).w (τ (R ω)), 2 * π - (R ω).X (τ (R ω))) :=
      planeMarks_record _ _ _
    change ((planeMarks (ξ ω)).2, H ω) ∈ canonicalGapEvent q ρ (-μ) at hf
    rw [hz] at hf
    simpa only [planeSolver, hz] using inward_eq_canonical hρ hsolve hf
  let K (z : PlaneRecord) := W.map (fun b => planeSolver q ρ μ (z,b))
  have hΨ := measurable_planeSolver (μ := μ) hq hρ
  have hK : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have heq : (fun z => K z A) = fun z => W (Prod.mk z ⁻¹' (planeSolver q ρ μ ⁻¹' A)) := by
      funext z
      exact Measure.map_apply (show Measurable (fun b => planeSolver q ρ μ (z,b)) from hΨ.comp measurable_prodMk_left) hA
    rw [heq]
    exact measurable_measure_prodMk_left (hΨ hA)
  have hGiven : Given Q ξ (G ∘ R) K := given_independent_solver hξ hH hi hΨ he
  have hcont : ∀ᵐ a ∂Q.map R, a ∈ planeCont := (ae_map_iff hR.aemeasurable measurableSet_planeCont).2 (ae_of_all _ hc)
  have hF' := aemeasurable_plane_record hcont hτ.aemeasurable ρ
  have hG' := aemeasurable_plane_inward hcont hτ.aemeasurable
  have hTransfer : Given (Q.map R) F G K := given_map_of_comp hR hF' hG' hK hGiven
  have hmap : (Q.map R).map F = Q.map ξ := AEMeasurable.map_map_of_aemeasurable hF' hR.aemeasurable
  apply given_kernel_congr hTransfer
  rw [hmap]
  have hL : ∀ᵐ z ∂Q.map ξ, z ∈ legalPlaneRecord ρ :=
    (ae_map_iff hξ.aemeasurable (measurableSet_legalPlaneRecord ρ)).2 hLegal
  exact hL.mono fun z hz => planeSolver_kernel_eq hρ hB hz

end IGBlueprint.Lib.N20_0
