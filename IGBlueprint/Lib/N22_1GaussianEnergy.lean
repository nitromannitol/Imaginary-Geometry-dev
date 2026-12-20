import IGBlueprint.Lib.N30_2ZeroBoundaryIso
import IGBlueprint.Lib.N22_1EnergyOrthogonal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open N30_2ZeroBoundaryIso N30_2MultiplierRiesz

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Opens ℂ} {h : Ω→DistOn U}

/-- The full completed energy isometry takes values in the Gaussian
Hilbert space of the field's ambient test pairings. -/
theorem zbIso_mem_gaussSpace (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U)
    (v : gradClosure U (zeroSpace U)) : zbIso hh hU v∈gaussSpace (fun φ ω=>h ω φ) (memLp_eval hh) := by
  refine (denseRange_gradLin U).induction_on v ?_ (fun f=>?_)
  · exact (Submodule.isClosed_topologicalClosure _).preimage (zbIso hh hU).continuous
  · rw [zbIso_gradLin]
    exact toLp_mem_gaussSpace (memLp_eval hh) (cmTestOn f)

/-- Orthogonality of completed energy coordinates to the collar tests
implies independence of the associated Gaussian noise from the entire
observed collar field, simultaneously across all of its tests. -/
theorem zbIso_indep_tests (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U)
    {I J : Type*} (v : I→gradClosure U (zeroSpace U)) (φ : J→TestOn U)
    (ho : ∀ i j,⟪v i,testVector (φ j)⟫=0) :
    IndepFun (fun ω i=>zbIso hh hU (v i) ω) (fun ω j=>h ω (φ j)) P := by
  apply indepFun_of_inner_eq_zero hh.process.gaussian hh.process.centered (memLp_eval hh)
    (fun i=>zbIso hh hU (v i)) (fun i=>zbIso_mem_gaussSpace hh hU (v i)) φ
  intro i j
  rw [←zbIso_riesz hh hU, (zbIso hh hU).inner_map_map]
  exact ho i j

end IGBlueprint.Lib.N22_1
