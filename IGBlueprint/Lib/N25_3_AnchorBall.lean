import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N25_2Pin

/-! 25.3: a disk inside the observed window carrying a unit mass test. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem AnchorBall {O : Window} (ho : (points O).Nonempty) :
    ∃ (V : Window) (ε : ℝ) (α : PlaneTest), 0 < ε ∧
      (points V).Nonempty ∧ ZBAdmissible V ∧ IGBlueprint.mass α = 1 ∧
      Disjoint (tsupport α) (points V) ∧
      tsupport α ⊆ points (nbhdO ε (points V)ᶜ) ∧ points (nbhdO ε (points V)ᶜ) ⊆ points O := by
  obtain ⟨z, hz⟩ := ho
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 O.isOpen z hz
  set ε : ℝ := R / 4 with hεdef
  have hε : 0 < ε := by positivity
  set V : Window := ⟨(closedBall z ε)ᶜ, isClosed_closedBall.isOpen_compl⟩ with hVdef
  set W : Window := ⟨ball z ε, isOpen_ball⟩ with hWdef
  have hWne : (points W).Nonempty := ⟨z, mem_ball_self hε⟩
  set α : PlaneTest := InteractingSLE.GFF.testIncl W ⊤ (IGBlueprint.unitTest W) with hαdef
  have hαc : (α : ℂ → ℝ) = (IGBlueprint.unitTest W : ℂ → ℝ) :=
    InteractingSLE.GFF.coe_testIncl le_top _
  have hαs : tsupport (α : ℂ → ℝ) ⊆ ball z ε := by
    rw [hαc]; exact (IGBlueprint.unitTest W).tsupport_subset
  have hKc : (points V)ᶜ = closedBall z ε := compl_compl _
  have hVne : (points V).Nonempty := by
    refine ⟨z + ((2 * ε : ℝ) : ℂ), fun h => ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
    linarith
  refine ⟨V, ε, α, hε, hVne, ?_, ?_, ?_, ?_, ?_⟩
  · exact zbAdmissible_of_disjoint_ball (c := z) hε
      (disjoint_compl_left.mono_right ball_subset_closedBall)
  · rw [hαdef, N25_2.mass_testIncl]
    exact N25_2Pin.mass_unitTest hWne
  · exact disjoint_compl_right.mono_left (hαs.trans ball_subset_closedBall)
  · intro x hx
    change x ∈ thickening ε (points V)ᶜ
    rw [hKc]
    exact self_subset_thickening hε _ (ball_subset_closedBall (hαs hx))
  · intro x hx
    change x ∈ thickening ε (points V)ᶜ at hx
    rw [hKc, mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    refine hball (mem_ball.2 ?_)
    have h1 := dist_triangle x y z
    rw [mem_closedBall] at hy
    linarith

end IGBlueprint.Lib.N25_3
