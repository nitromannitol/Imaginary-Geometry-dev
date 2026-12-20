import IGBlueprint.Lib.N22_1GaussianEnergy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open N30_2ZeroBoundaryIso N30_2MultiplierRiesz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Opens ℂ} {h : Ω→DistOn U}

/-- The projected Gaussian coordinate in the closed span of observed
field tests has a representative measurable in the observation sigma
field. This uses the closed `L²` conditional-expectation subspace. -/
theorem obs_projection_measurable (hh : IsZeroBoundaryGFF U h P) (hU : ZBAdmissible U)
    {J : Type*} (φ : J→TestOn U) {v : gradClosure U (zeroSpace U)}
    (hv : v∈(Submodule.span ℝ (Set.range fun j=>testVector (φ j))).topologicalClosure) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun ω j=>h ω (φ j)) MeasurableSpace.pi]
      (fun ω=>zbIso hh hU v ω) P := by
  let G : MeasurableSpace Ω := MeasurableSpace.comap (fun ω j=>h ω (φ j)) MeasurableSpace.pi
  letI : MeasurableSpace Ω := mΩ
  have hG : G ≤ mΩ := by
    have hM : Measurable (fun ω j=>h ω (φ j)) := measurable_pi_iff.2 fun j=>(measurable_distOn_apply (φ j)).comp hh.measurable
    exact hM.comap_le
  let X := zbIso hh hU
  let S := Submodule.span ℝ (Set.range fun j=>testVector (φ j))
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  have hclosed : IsClosed {w : gradClosure U (zeroSpace U)|X w∈lpMeas ℝ ℝ G 2 P} :=
    (isComplete_aestronglyMeasurable (F:=ℝ) (p:=2) (μ:=P) hG).isClosed.preimage X.continuous
  have hspan : (S:Set _)⊆{w|X w∈lpMeas ℝ ℝ G 2 P} := by
    intro w hw
    change X w∈lpMeas ℝ ℝ G 2 P
    apply Submodule.span_induction (p:=fun w _=>X w∈lpMeas ℝ ℝ G 2 P) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j,rfl⟩
      rw [show X (testVector (φ j))=(memLp_eval hh (φ j)).toLp _ from zbIso_riesz hh hU (φ j)]
      apply (mem_lpMeas_iff_aestronglyMeasurable).2
      have hObs : Measurable[G] (fun ω j=>h ω (φ j)) := Measurable.of_comap_le le_rfl
      have hm : Measurable[G] (fun ω=>h ω (φ j)) := (measurable_pi_apply j : Measurable (fun f : J→ℝ=>f j)).comp hObs
      exact hm.aestronglyMeasurable.congr (memLp_eval hh (φ j)).coeFn_toLp.symm
    · simp
    · intro a b ha hb ha' hb'
      rw [map_add]
      exact Submodule.add_mem _ ha' hb'
    · intro a w hw hw'
      rw [map_smul]
      exact Submodule.smul_mem _ _ hw'
  exact (mem_lpMeas_iff_aestronglyMeasurable (𝕜:=ℝ)).1 (closure_minimal hspan hclosed hv)

end IGBlueprint.Lib.N22_1
