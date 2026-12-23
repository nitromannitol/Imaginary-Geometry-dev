import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N33_1FinBdField
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N7_4FinL

/-!
# Node 56.9: the branches to prescribed targets are measurable

`targetStep`: the step `TargetStep`. At a real target the branch is a chordal path of the recentred field in a chart. At an interior target it is
the image of the lift `fullLift`, which is measurable by the clause `liftedGeometry` of 66.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_9Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {w : Word}

theorem measurable_coverDisk (u : ℂ) : Measurable (coverDisk u) := by
  have h1 : ContinuousOn (coverDisk u) {pt 0}ᶜ := fun x hx => (continuousAt_coverDisk u hx).continuousWithinAt
  have h2 : Measurable (({pt 0}ᶜ : Set Sph).piecewise (coverDisk u) fun _ => pt 0) :=
    h1.measurable_piecewise continuousOn_const (measurableSet_singleton _).compl
  convert h2 using 1
  funext x
  by_cases hx : x = pt 0
  · rw [hx, piecewise_eq_of_notMem _ _ _ (by simp)]; exact ite_eq_left rfl
  · rw [piecewise_eq_of_mem _ _ _ hx]

/-- The radial path is measurable. -/
theorem aem_radial {u : ℂ} (h : liftedGeometry K w u) : AEMeasurable (radialPath K w u) (w.field K) := by
  obtain ⟨-, h1, h2⟩ := h
  refine (aem_map (measurable_coverDisk u) h1 (h2.mono fun g h => h.1.1.2.2.2.2.1)).congr ?_
  exact h2.mono fun g h => h.1.1.2.2.2.2.2

theorem retarget_ordered (hw : w.ordered) (K : ℝ) {e : ℝ} (he : e ≠ 0) : (w.retarget K e).ordered := by
  unfold Word.retarget
  split_ifs with h
  · exact N35_3.positive_ordered hw K h
  · exact N15_3.ordered_swap (N35_3.positive_ordered (N15_3.ordered_swap hw) K
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) he)))

theorem targetStep : TargetStep := by
  intro K w v hK hw hv hL
  by_cases h0 : v = pt 0
  · have e : targetBranch K w v = fun _ => Curve.const (pt 0) := funext fun h => ite_eq_left h0
    rw [e]; exact aemeasurable_const
  by_cases h1 : v = pole
  · have e : targetBranch K w v = graphPath K w := funext fun h => (ite_eq_right h0).trans (ite_eq_left h1)
    rw [e]; exact (N7_4Fin.meas_graph hK hw).aemeasurable
  by_cases h2 : v ∈ half
  · have e : targetBranch K w v = fun h => (radialPath K w (value v) h).map (diskToHalf (value v)) :=
      funext fun h => (ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_left h2))
    obtain ⟨u, hu, rfl⟩ := h2
    have hc := IGBlueprint.Lib.N59_2Fin.continuous_diskToHalf u hu
    rw [e]
    exact aem_map (F := diskToHalf u) hc.measurable (aem_radial (hL u hu)) (ae_of_all _ fun _ => hc.continuousOn)
  · have hf : v ∈ frontier half := by
      rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨hv, h2⟩
    rcases N17_2Far.frontier_half_cases hf with h | ⟨r, rfl⟩
    · exact absurd h h1
    · have hr : r ≠ 0 := fun h => h0 (by rw [h, Complex.ofReal_zero])
      have e : targetBranch K w (pt (r : ℂ)) = fun h => (graphPath K (w.retarget K r) (targetField K r h)).map (targetMap r) :=
        funext fun h => (ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2))
      have hc := N33_1Fin.continuous_targetMap hr
      rw [e]
      exact aem_map hc.measurable ((N7_4Fin.meas_graph hK (retarget_ordered hw K hr)).comp
        (N33_1FinBd.measurable_targetField hr)).aemeasurable (ae_of_all _ fun _ => hc.continuousOn)

end IGBlueprint.Lib.N56_9Fin
