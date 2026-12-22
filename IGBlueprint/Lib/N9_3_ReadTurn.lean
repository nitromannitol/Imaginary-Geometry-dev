import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_HitSet

set_option autoImplicit false

/-! 9.3/45. The turned chart and the first arc are Borel functions of the pass history. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem ReadTurn (s : Side) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (x v : ℝ) :
    ∃ D : Set (ℕ → Curve × Word × Bool × (Sph → Sph)), MeasurableSet D ∧
      ∃ G : (ℕ → Curve × Word × Bool × (Sph → Sph)) → SphereMap, Measurable G ∧
      ∀ p : Pass, p.side = s → p.good →
        (p.endHistory ∈ D ↔ ¬ ((p.arc.map f).finiteTrace ∩ Metric.ball (x:ℂ) v).Nonempty) ∧
        EqOn (G p.endHistory) (f ∘ p.retained.chart ∘ exchange) (closure half) := by
  let Ff : N7_3Pocket.BankMap := ⟨fun z => f z, hf.restrict⟩
  have hFf : ∀ {z : Sph}, z ∈ closure half → N7_3Pocket.fillChart Ff z = f z :=
    fun {z} hz => N7_3Pocket.fill_at Ff hz
  have hFm : Measurable (N7_3Pocket.fillChart Ff) := by
    unfold N7_3Pocket.fillChart
    exact Measurable.dite Ff.continuous.measurable measurable_const isClosed_closure.measurableSet
  let D : Set (ℕ → Curve × Word × Bool × (Sph → Sph)) :=
    (fun hist => N42_1RecordOperations.mapCurve Ff (N7_3Geometry.arcOf hist)) ⁻¹'
      {c : Curve | (c.finiteTrace ∩ Metric.ball (x:ℂ) v).Nonempty}ᶜ
  have hD : MeasurableSet D :=
    (HitSet (x:ℂ) v).compl.preimage
      (N42_1RecordOperations.measurable_mapCurve.comp
        (measurable_const.prodMk N7_3Geometry.measurable_arcOf))
  let G : (ℕ → Curve × Word × Bool × (Sph → Sph)) → SphereMap := fun hist z =>
    if z ∈ closure half then
      N7_3Pocket.fillChart Ff (N7_3Pocket.fillChart
        (N7_3Pocket.wallChartAt s.opp s.opp.sign (N7_3Geometry.arcOf hist)) (exchange z))
    else pole
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun z => ?_
    by_cases hz : z ∈ closure half
    · have hez := N7_3Pocket.exchange_mem_closure_half hz
      have e : (fun hist => G hist z) = fun hist => N7_3Pocket.fillChart Ff
          (N7_3Pocket.wallChartAt s.opp s.opp.sign (N7_3Geometry.arcOf hist) ⟨exchange z, hez⟩) := by
        funext hist
        simp only [G, if_pos hz]
        rw [N7_3Pocket.fill_at _ hez]
      rw [e]
      exact hFm.comp ((ContinuousMap.measurable_eval _).comp
        ((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp N7_3Geometry.measurable_arcOf))
    · have e : (fun hist => G hist z) = fun _ => pole := by
        funext hist
        simp only [G, if_neg hz]
      rw [e]
      exact measurable_const
  refine ⟨D, hD, G, hG, fun p hps hp => ?_⟩
  have harc : N7_3Geometry.arcOf p.endHistory = p.arc := rfl
  have htr : p.arc.trace ⊆ closure half := hp.2.1.2.2
  refine ⟨?_, fun z hz => ?_⟩
  · have e : N42_1RecordOperations.mapCurve Ff (N7_3Geometry.arcOf p.endHistory) = p.arc.map f := by
      rw [harc]
      exact N42_1RecordOperations.mapCurve_eq hf (fun _ => rfl) htr
    simp only [D, mem_preimage, mem_compl_iff, mem_setOf_eq, e]
  · have hfp := N7_3Pocket.full_ray_pocket hp.2.2.1 hp.2.1 hp.2.2.2.1
    have hspec : N9_8.ispec p.arc p.side.opp.sign p.retained := hfp.1
    have hfit := N7_3Pocket.wallChartAt_spec (s := p.side.opp) (x := p.side.opp.sign)
      (N7_3OnePass.sign_mem_ray _) hspec
    have hez := N7_3Pocket.exchange_mem_closure_half hz
    have h1 := hfit hez
    have h2 := N7_3OnePass.pocket_maps hspec.1 hez
    simp only [G, if_pos hz, harc, ← hps]
    rw [h1, hFf h2]
    rfl

end IGBlueprint.Lib.N9_3
