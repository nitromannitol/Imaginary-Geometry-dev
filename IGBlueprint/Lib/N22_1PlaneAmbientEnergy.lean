import IGBlueprint.Lib.N22_1AmbientResidual
import SupercriticalConformalCovariance.Markov.GeneralExtLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov N30_2EnergyDistribution N30_2MultiplierRiesz
open SupercriticalConformalCovariance.Markov

/-- The plane zero extension uses the same restricted-test Riesz vector
as a proper window. Its construction needs only the Greenian complement. -/
theorem ambientRiesz_eq_plane_rieszFun (V : Window) (φ : PlaneTest) :
    ambientRiesz V φ=rieszFun V ((V:Set ℂ).indicator φ) := by
  unfold ambientRiesz rieszFun
  rw [testMeasPos_indicator V.isOpen.measurableSet,testMeasNeg_indicator V.isOpen.measurableSet]

theorem plane_ambient_cov_eq_inner {V : Window} (hV : ZBAdmissible V) (φ ψ : PlaneTest) :
    greenCov (points V) φ ψ=⟪ambientVector V φ,ambientVector V ψ⟫ := by
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  change zeroGFFTestCov V φ ψ=⟪ambientRiesz V φ,ambientRiesz V ψ⟫
  rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
    inner_rieszFun (admissible_indicator_test hh hV φ) (admissible_indicator_test hh hV ψ),
    zeroGFFTestCov_indicator V φ.continuous φ.hasCompactSupport ψ.continuous ψ.hasCompactSupport]

/-- Completed inclusion preserves the full plane ambient test pairing. -/
theorem plane_ambient_inner_incl {V A : Window} (hV : ZBAdmissible V)
    (hAV : A≤V) (hAne : (A:Set ℂ).Nonempty) (φ : PlaneTest)
    (v : gradClosure A (zeroSpace A)) :
    ⟪ambientVector V φ,inclEnergy hAV v⟫=⟪ambientVector A φ,v⟫ := by
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  have hA := zbAdmissible_mono hAV hV
  refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (inclEnergy hAV).continuous) (continuous_const.inner continuous_id)
  · rw [inclEnergy_gradLin]
    change ⟪ambientRiesz V φ,gradFeat V (inclEnergyTest hAV f).1⟫=⟪ambientRiesz A φ,gradFeat A f.1⟫
    rw [ambientRiesz_eq_plane_rieszFun,ambientRiesz_eq_plane_rieszFun,
      inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen (hAne.mono hAV)) φ (inclEnergyTest hAV f).2,
      inner_rieszFun_indicator_gradFeat hh hA (exists_pos_energy_zeroSpace_m7d A.isOpen hAne) φ f.2]
    rfl

/-- The true canonical plane noise coordinates are exactly the actual
ambient Riesz vectors in the Cameron-Martin isometry. -/
theorem plane_ambient_zbExt_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    (V : Window) (φ : PlaneTest) :
    zbExt hh V φ=ᵐ[P] fun ω=>cmIso hh V (ambientVector V φ) ω := by
  refine (zbExt_ae hh V φ).trans ?_
  have he : extVec hh V ((V:Set ℂ).indicator φ)=cmIso hh V (ambientVector V φ) := by
    unfold extVec ambientVector
    congr 1
    exact Subtype.ext (ambientRiesz_eq_plane_rieszFun V φ).symm
  rw [he]

end IGBlueprint.Lib.N22_1
