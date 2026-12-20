import IGBlueprint.Lib.N22_1AbsoluteCenterMarginal
import IGBlueprint.Lib.N22_1ExteriorModeTests
import IGBlueprint.Lib.N22_1CapacityLower

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 N25_2 QuantumZipper.CA.Koebe

/-- The center slab can be based arbitrarily far in the past, using a
single system of exterior tests valid over every actual compact exit. -/
theorem exists_early_center {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : Measurable h)
    {p : Seed} {U V : Window} (hV : exitWindow V U)
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    (hField : J.map Prod.snd=(P.prod volume).map (model 1 h)) (s₀ : ℝ) :
    ∃ (B δ s : ℝ) (a f g : TestOn puncPlane), 0<B ∧ points V⊆closedBall 0 B ∧
      0<δ ∧ δ<B⁻¹ ∧ (∀ z,0≤a z) ∧ (∫ z,a z)=1 ∧
      (∀ z,δ<‖z‖→a z=0) ∧ (∀ (c : Circle) z,a (c*z)=a z) ∧
      (∀ z,f z=a z*z.re) ∧ (∀ z,g z=a z*z.im) ∧ 0<∫ z,a z*‖z‖^2 ∧
      s<s₀ ∧ (∀ᵐ x∂J,s≤x.1.exitTime V) ∧ J.map (fun x=>centerValue x.1 p s)=volume := by
  obtain ⟨B₀,hB₀⟩ := (hV.2.2.1.isBounded.subset subset_closure).subset_closedBall (0:ℂ)
  let B := max B₀ 1
  have hB : 0<B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hVB : points V⊆closedBall 0 B := hB₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨a,f,g,δ,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC⟩ := exists_exterior_mode_tests hB
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV.1
  let s := min (min s₀ (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)-1
  have hs₀ : s<s₀ := by dsimp [s];linarith [min_le_left (min s₀ (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),min_le_left s₀ (Real.log (r*koebeCovConst))]
  have hs : ∀ᵐ x∂J,s≤x.1.exitTime V := by
    filter_upwards [hJ.2.1] with x hx
    have hL := capacity_lower_of_exit hr hrV hx.1 hx.2.1.1
    dsimp [s]
    linarith [min_le_left (min s₀ (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),min_le_right s₀ (Real.log (r*koebeCovConst))]
  have hv : 0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s := by
    dsimp [s]
    linarith [min_le_right (min s₀ (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)]
  refine ⟨B,δ,s,a,f,g,hB,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC,hs₀,hs,?_⟩
  exact absolute_center_marginal hh hJ hField hV.1 hB hVB (inv_pos.2 hB) le_rfl hδ hδB a ha0 ha has har hs hv

end IGBlueprint.Lib.N22_1
