import IGBlueprint.Lib.N78_MuaTxt
import IGBlueprint.Lib.N14_3StrictMeanLimitDet
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N79_1PosTubEdg

/-!
# Node 78.1, measurable leaves of `means_exist`: `edgeExt`

`ext_cont`: `edgeExt` is continuous on the half plane `re w < modulus` (a Poisson integral of a bounded continuous function).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Muc

open IGBlueprint

variable {I : AnnularCut}

/-- The periodic part of the edge angle is bounded. -/
theorem edge_bdd (hI : I.marked) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |I.edgeAngle u - u| ≤ M := by
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hc : Continuous fun u : ℝ => I.edgeAngle u - u := (I.edgeAngle_continuous hI).sub continuous_id
  have hp : Function.Periodic (fun u : ℝ => I.edgeAngle u - u) fullTurn := fun u => by
    have := N79_1Pos.edge_turn hI u
    show I.edgeAngle (u + fullTurn) - (u + fullTurn) = _
    linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := fullTurn)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ hT u
  have e' : I.edgeAngle u - u = I.edgeAngle y - y := e
  rw [e']
  exact (hM y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)

theorem ext_cont (hI : I.marked) : ContinuousOn I.edgeExt {w : ℂ | w.re < I.modulus} := by
  obtain ⟨M, h0, hM⟩ := edge_bdd hI
  have hc : Continuous fun u : ℝ => I.edgeAngle u - u := (I.edgeAngle_continuous hI).sub continuous_id
  intro w hw
  refine ContinuousWithinAt.add Complex.continuous_im.continuousWithinAt ?_
  refine ContinuousAt.continuousWithinAt ?_
  show Tendsto _ _ _
  refine tendsto_of_seq_tendsto fun x hx => ?_
  have hw' : -Complex.I * (w - (I.modulus : ℂ)) ∈ QuantumZipper.H := by
    show 0 < (-Complex.I * (w - (I.modulus : ℂ))).im
    simpa using hw
  refine N14_3Strict.tendsto_poissonIntegralH_of_ae hw' ((((continuous_id.sub continuous_const).const_mul (-Complex.I)).tendsto w).comp hx) h0
    (fun _ => hc.aestronglyMeasurable) (fun _ => .of_forall hM) (.of_forall fun _ => tendsto_const_nhds)

end IGBlueprint.Lib.N78_Muc
