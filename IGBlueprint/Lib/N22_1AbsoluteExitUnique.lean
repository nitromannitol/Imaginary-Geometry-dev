import IGBlueprint.Lib.N22_1AbsoluteRayUniqueness
import IGBlueprint.Lib.N22_1UniformEarlyCuts
import IGBlueprint.Lib.N22_1AbsoluteSlabCharComparison
import IGBlueprint.Lib.N22_1SlabCharExhaustion
import IGBlueprint.Lib.N22_1PuncturedFieldApprox
import IGBlueprint.Lib.N22_1JointEqFromPuncturedChar
import IGBlueprint.Lib.N21_3CharUnique

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 QuantumZipper.RS RadTransfer

/-- Any two full absolute compact-exit laws with the unpinned
whole-plane field marginal coincide as joint measures. -/
theorem absolute_exit_unique {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsWholePlaneGFF h P) {p : Seed} (hp : p.good) {U V : Window} (hV : exitWindow V U)
    {J J' : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J) (hJ' : AbsoluteExitLaw p V J')
    (hField : J.map Prod.snd=(P.prod volume).map (model 1 h))
    (hField' : J'.map Prod.snd=(P.prod volume).map (model 1 h)) :
    J=J' := by
  obtain ⟨B,δ,base,a,f,g,hB,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hMoment,_,hvar,hEarly⟩ :=
    uniform_early_cuts hV 0
  have hr : 0<B⁻¹ := inv_pos.2 hB
  have hs (s : ℝ) (h : s≤base) : ∀ᵐ x∂J,s≤x.1.exitTime V :=
    hJ.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hs' (s : ℝ) (h : s≤base) : ∀ᵐ x∂J',s≤x.1.exitTime V :=
    hJ'.2.1.mono fun x hx=>h.trans (hEarly x.1 hx.1 hx.2.1)
  have hv (s : ℝ) (h : s≤base) : 0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s := by linarith
  have hCenter (s : ℝ) (h : s≤base) := absolute_center_marginal hh.measurable hJ hField hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs s h) (hv s h)
  have hCenter' (s : ℝ) (h : s≤base) := absolute_center_marginal hh.measurable hJ' hField' hV.1 hB hVB
    hr le_rfl hδ hδB a ha0 ha has har (hs' s h) (hv s h)
  obtain ⟨W,hW,hBW,hW0⟩ := exists_wiener
  letI := hW
  let ν := W.prod W
  have hν (n : ℕ) : IsBrownianReal (entranceIncrement bilateralNoise n) ν :=
    isBrownianReal_entranceIncrement hBW.toIsPreBrownianReal n
  obtain ⟨hRay,X,hPre,hGap⟩ := absolute_ray_uniqueness hp hJ hJ' hs hs' hCenter hCenter'
    hV.1 hB hVB hδ hδB a f g ha0 ha has har hfr hgi hMoment.ne' hvar.le hν hBW hW0
  have hRayCenter : (J.map Prod.fst).map (fun e=>centerValue e p base)=volume := by
    rw [Measure.map_map (measurable_centerValue p base) measurable_fst]
    exact hCenter base le_rfl
  letI : SigmaFinite (J.map Prod.fst) := by
    apply SigmaFinite.of_map _ (measurable_centerValue p base).aemeasurable
    rw [hRayCenter]
    infer_instance
  apply joint_eq_of_punctured_char hRay
  · intro φ
    obtain ⟨ψ,hψ,hAE⟩ := punctured_field_ae_approx hh ((mass_planeTest a).trans ha) (away_planeTest a) φ
    have h1 : ∀ᵐ g∂J.map Prod.snd,Tendsto (fun n=>g (ψ n)) atTop (𝓝 (g φ)) := by rw [hField];exact hAE
    have h2 : ∀ᵐ g∂J'.map Prod.snd,Tendsto (fun n=>g (ψ n)) atTop (𝓝 (g φ)) := by rw [hField'];exact hAE
    exact ⟨ψ,hψ,ae_of_ae_map measurable_snd.aemeasurable h1,ae_of_ae_map measurable_snd.aemeasurable h2⟩
  · intro φ hφ
    obtain ⟨s,hsbase,hSupport⟩ := exists_early_test_cut hV.1 φ hφ base
    have hSup : ∀ᵐ x∂J,tsupport φ⊆x.1.outside s :=
      hJ.2.1.mono fun x hx=>(hSupport x.1 hx.1 hx.2.1).2
    apply slab_char_exhaustion hRay ((measurable_centerValue p s).comp measurable_fst) φ
    intro n
    exact absolute_slab_char_comparison hh hp hJ hJ' hField hField' hRay
      (hs s hsbase.le) (hs' s hsbase.le) (hCenter s hsbase.le) (hCenter' s hsbase.le)
      hV.1 hB hVB hr le_rfl hδ hδB a ha0 ha has har (hv s hsbase.le).le hν hPre (hGap s hsbase.le)
      φ hSup (show -(n+1:ℝ)<n+1 by linarith [show (0:ℝ)≤(n:ℝ) by positivity])

end IGBlueprint.Lib.N22_1
