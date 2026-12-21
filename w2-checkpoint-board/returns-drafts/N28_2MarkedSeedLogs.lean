import IGBlueprint.Lib.N28_2EarlyMarkHistory
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N24_3

/-- The prescribed W3 inverse argument fixes the forward
holomorphic seed logarithms used in the annular proof. -/
theorem marked_seed_logs {c : InteriorChart} (hc : c.good)
    (hUC : IsSimplyConnected (points c.U)) (h0 : (0:ℂ)∈points c.U) :
    ∃ D K : ℂ→ℂ,DifferentiableOn ℂ D (points c.U) ∧ DifferentiableOn ℂ K (points c.U) ∧
      (∀ z∈points c.U,Complex.exp (D z)=deriv c.f z ∧ (D z).im= -totalChartArgument c (c.f z) ∧
        Complex.exp (K z)=N4_2.dd c.f z 0) ∧ D 0=K 0 := by
  obtain ⟨hf,hg⟩ := chart_bijections hc
  let a := fun z=> -totalChartArgument c (c.f z)
  have hcArg : ContinuousOn (totalChartArgument c) (points c.V) :=
    hc.2.2.2.2.2.2.1.congr (fun z hz=>totalChartArgument_eq c hz)
  have ha : Lift (points c.U) c.f a := by
    refine ⟨(hcArg.comp hf.1.continuousOn hf.2.mapsTo).neg,?_⟩
    intro z hz
    have h := chart_argument_inverse_deriv hc hz
    have h1 : ArgOf 0 (1:ℂ) := by simp [ArgOf,cis]
    simpa [a,one_div] using N5_3LiftDivide.argOf_quotient h1 h
  exact calibrated_seed_logs c.U.isOpen hUC hf.1 hf.2.injOn ha h0

end IGBlueprint.Lib.N28_2
