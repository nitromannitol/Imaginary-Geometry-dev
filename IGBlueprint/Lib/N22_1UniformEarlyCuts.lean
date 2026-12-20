import IGBlueprint.Lib.N22_1EarlyCenter
import IGBlueprint.Lib.N22_1EarlyMeanAgreement

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.CA.Koebe

/-- One exterior test system works uniformly at every sufficiently
early cut of every admissible stopped ray in the same exit window. -/
theorem uniform_early_cuts {U V : Window} (hV : exitWindow V U) (base : ℝ) :
    ∃ (B δ s : ℝ) (a f g : TestOn puncPlane),
      0<B ∧ points V⊆closedBall 0 B ∧ 0<δ ∧ δ<B⁻¹ ∧
      (∀ z,0≤a z) ∧ (∫ z,a z)=1 ∧ (∀ z,δ<‖z‖→a z=0) ∧
      (∀ (c : Circle) z,a (c*z)=a z) ∧ (∀ z,f z=a z*z.re) ∧ (∀ z,g z=a z*z.im) ∧
      0<∫ z,a z*‖z‖^2 ∧ s<base ∧
      0<greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹-s ∧
      ∀ e : PlaneRay,e.stoppedAt V→e.admissibleTo (e.exitTime V)→s≤e.exitTime V := by
  obtain ⟨B₀,hB₀⟩ := (hV.2.2.1.isBounded.subset subset_closure).subset_closedBall (0:ℂ)
  let B := max B₀ 1
  have hB : 0<B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hVB : points V⊆closedBall 0 B := hB₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨a,f,g,δ,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC⟩ := exists_exterior_mode_tests hB
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV.1
  let s := min (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)-1
  refine ⟨B,δ,s,a,f,g,hB,hVB,hδ,hδB,ha0,ha,has,har,hfr,hgi,hC,?_,?_,?_⟩
  · dsimp [s]
    linarith [min_le_left (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),
      min_le_left base (Real.log (r*koebeCovConst))]
  · dsimp [s]
    linarith [min_le_right (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹)]
  · intro e he hg
    have h := capacity_lower_of_exit hr hrV he hg.1
    dsimp [s]
    linarith [min_le_left (min base (Real.log (r*koebeCovConst))) (greenCov (ball (0:ℂ) B⁻¹) a a-Real.log B⁻¹),
      min_le_right base (Real.log (r*koebeCovConst))]

end IGBlueprint.Lib.N22_1
