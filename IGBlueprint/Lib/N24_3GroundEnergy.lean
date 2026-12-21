import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N30_2EnergyHarmonic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N24_3
open InteractingSLE.GFF
open IGBlueprint N30_2EnergyTesting N30_2MultiplierRiesz N30_2AmbientCov N30_2EnergyDistribution

/-- A compactly tested difference represented in the surviving domain's
completed energy is forced to vanish as soon as its normalized
Laplacian vanishes there. The density argument works on irregular
surviving windows. -/
theorem grounded_energy_unique {D : Window} (hD : ZBAdmissible D)
    {q : ℂ → ℝ} {v : gradClosure D (zeroSpace D)} (hq : EnergyRep v q)
    (hLap : ∀ f : zsSub D, (∫ z,q z*cmTestOn f z)=0) :
    v=0 ∧ ∀ φ : Test D, against q φ=0 := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  have hv : v=0 := by
    apply ext_inner_left ℝ
    intro w
    refine (denseRange_gradLin D).induction_on w ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    · have he : testVector (cmTestOn f)=gradLin D f := Subtype.ext (zbRiesz_cmTestOn hh hD f)
      rw [←he,hq,inner_zero_right,hLap]
  refine ⟨hv,fun φ=>?_⟩
  have hφ := hq φ
  rw [hv,inner_zero_right] at hφ
  exact hφ.symm

/-- The harmonic uniqueness step for the difference of two grounded
means, after the regular transformed boundary data and the cutoff
difference have been represented by genuine zero-boundary energy.
The source correction is paired with the same compact-test Riesz
vectors, including ambient tests crossing the hull. -/
theorem grounded_source_cancel {U D : Window} (hU : ZBAdmissible U)
    (hDU : D≤U) (hDne : (points D).Nonempty)
    {δ : ℂ→ℝ} {v : gradClosure D (zeroSpace D)} (hδ : EnergyRep v δ)
    (S T : Test U)
    (hLap : ∀ f : zsSub D, (∫ z,δ z*cmTestOn f z)=∫ z,f.1 z*(T z-S z)) :
    ∀ φ : Test D, against δ φ+
      greenCov (points D) S (testIncl D U φ)-
        greenCov (points D) T (testIncl D U φ)=0 := by
  have hD := zbAdmissible_mono hDU hU
  have hp := exists_pos_energy_zeroSpace_m7d D.isOpen hDne
  let wS : gradClosure D (zeroSpace D) := ⟨ambientRiesz D S,ambientRiesz_mem D S⟩
  let wT : gradClosure D (zeroSpace D) := ⟨ambientRiesz D T,ambientRiesz_mem D T⟩
  obtain ⟨Ω, _, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  have hv : v+wS-wT=0 := by
    apply ext_inner_left ℝ
    intro w
    refine (denseRange_gradLin D).induction_on w ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    · have he : testVector (cmTestOn f)=gradLin D f := Subtype.ext (zbRiesz_cmTestOn hh hD f)
      rw [inner_sub_right,inner_add_right,inner_zero_right,←he,hδ,hLap,he]
      change _+⟪gradFeat D f,wS.1⟫-⟪gradFeat D f,wT.1⟫=0
      rw [real_inner_comm wS.1 (gradFeat D f),real_inner_comm wT.1 (gradFeat D f)]
      change _+⟪ambientRiesz D S,gradFeat D f⟫-⟪ambientRiesz D T,gradFeat D f⟫=0
      rw [inner_ambientRiesz_gradFeat hU hDU hp S f.2,
        inner_ambientRiesz_gradFeat hU hDU hp T f.2]
      have hI (g : Test U) : Integrable (fun z=>f.1 z*g z) :=
        (f.2.1.continuous.mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
      have hEq : (fun z=>f.1 z*(T z-S z))=(fun z=>f.1 z*T z-f.1 z*S z) := by
        funext z;ring
      rw [hEq,integral_sub (hI T) (hI S)]
      ring
  intro φ
  have he : ambientRiesz D (testIncl D U φ)=zbRiesz D φ := by
    let u : gradClosure D (zeroSpace D) :=
      ⟨ambientRiesz D (testIncl D U φ),ambientRiesz_mem D _⟩
    suffices hu : u=testVector φ from congrArg Subtype.val hu
    apply ext_inner_left ℝ
    intro r
    refine (denseRange_gradLin D).induction_on r ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    · rw [real_inner_comm,show ⟪gradLin D f,testVector φ⟫=⟪testVector φ,gradLin D f⟫ from real_inner_comm _ _]
      change ⟪ambientRiesz D (testIncl D U φ),gradFeat D f⟫=⟪zbRiesz D φ,gradFeat D f⟫
      rw [inner_ambientRiesz_gradFeat hU hDU hp _ f.2,inner_zbRiesz_gradFeat hD hp _ f.2,coe_testIncl hDU]
  have hzero : ⟪testVector φ,v+wS-wT⟫=0 := by rw [hv,inner_zero_right]
  rw [inner_sub_right,inner_add_right,hδ] at hzero
  change _+⟪zbRiesz D φ,ambientRiesz D S⟫-⟪zbRiesz D φ,ambientRiesz D T⟫=0 at hzero
  change against δ φ+
    zeroGFFTestCov D S (testIncl D U φ)-zeroGFFTestCov D T (testIncl D U φ)=0
  rw [ambient_cov_eq_inner hU hDU,ambient_cov_eq_inner hU hDU,he]
  rw [real_inner_comm (zbRiesz D φ) (ambientRiesz D S),real_inner_comm (zbRiesz D φ) (ambientRiesz D T)]
  exact hzero

end IGBlueprint.Lib.N24_3
