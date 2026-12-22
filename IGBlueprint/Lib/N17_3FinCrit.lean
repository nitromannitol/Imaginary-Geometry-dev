import IGBlueprint.Lib.N17_3FinArms
import IGBlueprint.Lib.N17_3FinCouple
import IGBlueprint.Lib.N17_3FinRead
import IGBlueprint.Lib.N17_2Close

/-!
# Node 17.3: the critical chord is reversible

`crit_step`: the couplings of the reversed law and the law pass from level `m` to level `m + 1`, by the coupling for
fixed arms and a mixture over the arms. `crit_star`: the critical law is invariant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CoupledOn
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.N17_2Layout (mapK measurable_mapK)

attribute [local instance] sphMetric sph_secondCountable
attribute [-instance] curveTopology

variable {K : ℝ}

theorem bind_moved {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (m : Measure X)
    (κ : Kernel X Y) {W : Y → Z} (hW : Measurable W) : (m.bind κ).map W = m.bind fun a => (κ a).map W := by
  have hm : Measurable fun a => (κ a).map W := (Measure.measurable_map W hW).comp κ.measurable
  ext s hs
  rw [Measure.map_apply hW hs, Measure.bind_apply (hW hs) κ.measurable.aemeasurable,
    Measure.bind_apply hs hm.aemeasurable]
  exact lintegral_congr fun a => (Measure.map_apply hW hs).symm

theorem bind_inv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} (κ : Kernel X Y) {g : X → X}
    (hg : Measurable g) (h : m.map g = m) : m.bind κ = m.bind (κ.comap g hg) := by
  ext s hs
  conv_lhs => rw [← h]
  rw [Measure.bind_apply hs κ.measurable.aemeasurable,
    Measure.bind_apply hs (κ.comap g hg).measurable.aemeasurable, lintegral_map (κ.measurable_coe hs) hg]
  rfl

/-- **The step.** -/
theorem crit_step (hK : narrow K) (ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (ih : ∀ C : Chamber, C.marked → C.U ⊆ half →
      CoupledOn (N17_2Raw.E32 ε m) (inChart C.chart (back K)) (inChart C.chart (critical K)))
    (C : Chamber) (hC : C.marked) (hCh : C.U ⊆ half) :
    CoupledOn (N17_2Raw.E32 ε (m + 1)) (inChart C.chart (back K)) (inChart C.chart (critical K)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hP := scaled_crit hK
  have hQ := scaled_back hK
  have pP : IsProbabilityMeasure (critical K) := N3_2.prob_adj hK0 _ _
  have pQ : IsProbabilityMeasure (back K) := by unfold back; infer_instance
  by_cases hsmall : sDiam (closure C.U) < ε
  · exact N17_2Big.small_case hQ.trace hP.trace hC hsmall (m + 1)
  obtain ⟨z, ⟨hz, hzn⟩, hz0, hz1⟩ := N17_2Far.exists_far_cut C hC hCh hε (not_lt.1 hsmall)
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, x ≠ 0 ∧ z = realPt x := by
    rcases N17_2Far.frontier_half_cases hz with h | ⟨x, h⟩
    · exact absurd (Or.inr h) hzn
    · refine ⟨x, fun h0 => hzn (Or.inl ?_), h⟩
      rw [h, h0]; exact N7_3Fin.realPt_zero
  obtain ⟨T, hT⟩ := exists_reads hK hx
  rw [← hT.zero] at hz0 hz1
  obtain ⟨κ, mκ, hS, hκ⟩ := arms_kernel hK
  have pm : IsProbabilityMeasure (stripArms (dual K)) := strip_prob (par_near hK)
  have hrefl := strip_reflect hK
  have mK := measurable_mapK (chart_spec hC).1.1.2
  have w1 : Measurable fun c : Curve => mapK C.chart ((turn true c).map (smH.trans T)) :=
    mK.comp (measurable_moved _ true)
  have w2 : Measurable fun c : Curve => mapK C.chart (c.map T) := mK.comp (measurable_plain T)
  have e1 : inChart C.chart (back K) = (stripArms (dual K)).bind fun a =>
      (κ (reflectArms a)).map fun c => mapK C.chart ((turn true c).map (smH.trans T)) := by
    rw [N17_2Layout.inChart_eq hQ.trace, ← hT.lawBack, Measure.map_map mK (measurable_moved _ true),
      hS.trans (bind_inv κ measurable_reflect hrefl)]
    exact bind_moved _ (κ.comap _ measurable_reflect) w1
  have e2 : inChart C.chart (critical K) = (stripArms (dual K)).bind fun a =>
      (κ a).map fun c => mapK C.chart (c.map T) := by
    rw [N17_2Layout.inChart_eq hP.trace, ← hT.law, Measure.map_map mK (measurable_plain T), hS]
    exact bind_moved _ κ w2
  rw [e1, e2]
  refine coupledOn_bind (N17_2Raw.isClosed_E32 ε (m + 1)) _ _ _
    ((Measure.measurable_map _ w1).comp (κ.measurable.comp measurable_reflect))
    ((Measure.measurable_map _ w2).comp κ.measurable) (Eventually.of_forall fun a =>
      ⟨by infer_instance, by infer_instance⟩) ?_
  have hκ' : ∀ᵐ a ∂stripArms (dual K), (∀ᵐ c ∂κ (reflectArms a), Passes (reflectArms a) c) ∧
      independentPieces (κ (reflectArms a)) (allGaps (reflectArms a)) fun C => inChart C.chart (critical K) := by
    have h := hκ
    rw [← hrefl] at h
    exact ae_of_ae_map measurable_reflect.aemeasurable h
  filter_upwards [hκ, hκ', gaps_reflect hK] with a h1 h2 h3
  exact arms_couple hP hQ hT.closed hT.pole hT.mark hT.carryBack hT.carry ih hC hCh hz0 hz1 h3 h2.2 h1.2 h2.1 h1.1

/-- **The critical chord is reversible.** -/
theorem crit_star (hK : narrow K) : (critical K).map starPath = critical K := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hP := scaled_crit hK
  have hb := reverse_back hK
  have pP : IsProbabilityMeasure (critical K) := N3_2.prob_adj hK0 _ _
  have pQ : IsProbabilityMeasure (reverseLaw (critical K)) := by
    rw [hb]; unfold back; infer_instance
  refine hb.symm.trans (N17_2Close.reverseLaw_eq_of_step (critical K) hP.dil hP.trace fun ε hε m ih C hC hCh => ?_)
  rw [hb] at ih ⊢
  exact crit_step hK ε hε m ih C hC hCh

end IGBlueprint.Lib.N17_3Fin
