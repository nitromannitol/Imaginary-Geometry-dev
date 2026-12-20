import IGBlueprint.Lib.N22_1PlaneAmbientEnergy
import IGBlueprint.Lib.N22_1PlaneCollarRange
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
open SupercriticalConformalCovariance.Markov
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2AmbientCov N30_2MultiplierRiesz

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→PlaneField}

/-- The adjoint of a whole-plane subdomain isometry reads the exact local
ambient Riesz vector of a mean-zero test. This avoids any unbounded
homogeneous-energy multiplier on the whole plane. -/
theorem plane_pair_adjoint (hh : IsWholePlaneGFF h P) {V : Window} (hV : ZBAdmissible V)
    (hVne : (points V).Nonempty) (φ : TestC0) :
    (cmIso hh V).toContinuousLinearMap.adjoint ((memLp_pair hh φ).toLp (pairProc h φ))=
      ambientVector V φ.1 := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪cmIso hh V u,(memLp_pair hh φ).toLp _⟫=⟪u,ambientVector V φ.1⟫
  refine (denseRange_gradLin V).induction_on u ?_ (fun f=>?_)
  · exact isClosed_eq ((cmIso hh V).continuous.inner continuous_const) (continuous_id.inner continuous_const)
  · rw [inner_cmIso_gradLin,real_inner_comm]
    change ∫ z,φ.1 z*f.1 z=⟪ambientRiesz V φ.1,gradFeat V f⟫
    rw [ambientRiesz_eq_plane_rieszFun,
      inner_rieszFun_indicator_gradFeat hh hV (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) φ.1 f.2]

/-- An actual plane collar predictor sequence transports in norm to the
same proper-domain predictor whenever the residual is common. -/
theorem plane_predictor_to_proper (hh : IsWholePlaneGFF h P) {V A : Window}
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty) (hAV : A≤V)
    (φ : TestC0) (χ : ℕ→TestC0) (w : gradClosure A (zeroSpace A))
    (hLim : Tendsto (fun n=>(memLp_pair hh (χ n)).toLp (pairProc h (χ n))) atTop
      (𝓝 ((memLp_pair hh φ).toLp (pairProc h φ)-cmIso hh A w))) :
    Tendsto (fun n=>ambientVector V (χ n).1) atTop (𝓝 (ambientVector V φ.1-inclEnergy hAV w)) := by
  let I := (cmIso hh V).toContinuousLinearMap
  have hI : I.adjoint (cmIso hh A w)=inclEnergy hAV w := by
    rw [←cmIso_inclEnergy hh hAV]
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (cmIso hh V).inner_map_map u (inclEnergy hAV w)
  have he := (I.adjoint.continuous.tendsto _).comp hLim
  change Tendsto (fun n=>I.adjoint ((memLp_pair hh (χ n)).toLp (pairProc h (χ n)))) atTop
    (𝓝 (I.adjoint ((memLp_pair hh φ).toLp (pairProc h φ)-cmIso hh A w))) at he
  simp only [map_sub] at he
  have hJ (q : TestC0) : I.adjoint ((memLp_pair hh q).toLp (pairProc h q))=ambientVector V q.1 :=
    plane_pair_adjoint hh hV hVne q
  simp_rw [hJ,hI] at he
  exact he

end IGBlueprint.Lib.N22_1
