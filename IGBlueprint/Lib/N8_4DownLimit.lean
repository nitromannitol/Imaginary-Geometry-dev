import IGBlueprint.Lib.N8_4Defs
import IGBlueprint.Lib.N8_2ArcDownEnd
import IGBlueprint.Lib.N8_2ArcFirst
import IGBlueprint.Lib.N7_2Algebra

/-!
# Node 8.4: the down limit, reduced to one pass with a far extra mark

The charts of the first pass may move: `near_map_moving` handles them. What is left is the weak
convergence of the right pass of the flipped walls, `FarPass`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N8_2Arc
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve)

namespace IGBlueprint.Lib.N8_4

/-- The pass down the flipped wall with one more step near the launch converges to the pass down
the flipped wall without it. Under `flip` the near step becomes a far one. -/
def FarPass (k : ℝ) : Prop :=
  ∀ (u : Wall) (a : ℕ → ℝ) (w : ℕ → Wall), u.valid → u.bottom < 0 →
    (∀ r, 0 ≤ r → u.val r ≤ 0) → (∀ j, u.diff j ≠ 0) → u.moving w → Tendsto a atTop (𝓝 0) →
    (∀ n, 0 < a n ∧ ∀ i, a n < (w n).pos i) →
    WeakFor Curve.fd atTop
      (fun n => passLaw k .right (nearWall ⟨u.bottom, (w n).steps⟩ (a n)).flip)
      (passLaw k .right u.flip)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

private theorem ae_trace {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) :
    ∀ᵐ c ∂passLaw k .right u, c.trace ⊆ closure half := by
  have hT : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  refine (ae_map_iff (N8_2PassPrem.measurable_codedArc _ _ _ _).aemeasurable hT).2 ?_
  exact (ae_codedArc_trace hk (N7_3Base.passWord_ok hk .right hu) _).mono fun h hh => hh.1

theorem downLimit_of_farPass {k : ℝ} (hk : ordinary k) (hfar : FarPass k) : DownLimit k := by
  intro y v ⟨_, hb, hval, hd, hF, a, w, hmov, ha, hpos, hev⟩
  have hw : ∀ n, (w n).valid ∧ (w n).bottom = y.2.bottom := fun n =>
    ⟨(hmov.2.1 n).1, (hmov.2.1 n).2.1⟩
  have hvalid : ∀ n, (nearWall ⟨y.2.bottom, (w n).steps⟩ (a n)).valid := by
    intro n
    have h1 : (⟨y.2.bottom, (w n).steps⟩ : Wall).valid := (hw n).1
    exact valid_nearWall h1 (hpos n).1 (hpos n).2
  have hfar' := hfar y.2 a w hmov.1 hb hval hd hmov ha hpos
  have hμ : ∀ n, IsProbabilityMeasure
      (passLaw k .right (nearWall ⟨y.2.bottom, (w n).steps⟩ (a n)).flip) := fun n =>
    isProbabilityMeasure_passLaw hk .right _
  have hν : IsProbabilityMeasure (passLaw k .right y.2.flip) :=
    isProbabilityMeasure_passLaw hk .right _
  have hνt := ae_trace hk (N7_2Algebra.Wall.valid_flip hmov.1)
  have hμt : ∀ n, ∀ᵐ c ∂passLaw k .right (nearWall ⟨y.2.bottom, (w n).steps⟩ (a n)).flip,
      c.trace ⊆ closure half := fun n => ae_trace hk (N7_2Algebra.Wall.valid_flip (hvalid n))
  have hmain : WeakFor Curve.fd atTop
      (fun n => (passLaw k .right (nearWall ⟨y.2.bottom, (w n).steps⟩ (a n)).flip).map
        (mapCurve (v n).1)) (downKer k y) := by
    have hPm : ∀ (F : C(K,Sph)) (μ : Measure Curve), IsProbabilityMeasure μ →
        (∀ᵐ c ∂μ, c.trace ⊆ closure half) → IsProbabilityMeasure (μ.map (mapCurve F)) := by
      intro F μ _ hμt'
      have hφ : Continuous fun c : Curve => c.map (N8_2CodeCont.foldChart F) :=
        N17_2Chart.continuous_mapCurve (N8_2CodeCont.continuous_foldChart F)
      rw [Measure.map_congr (hμt'.mono fun c hc => N8_2CodeCont.mapCurve_eq_foldChart F hc)]
      exact (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).2 inferInstance
    have hPν : IsProbabilityMeasure (downKer k y) := hPm y.1 _ hν hνt
    refine N8_2Prox.weakFor_of_near (fun n => hPm _ _ (hμ n) (hμt n)) fun ε hε => ?_
    exact (near_map_moving hμ hν hfar' hμt hνt hF hε).mono fun n h => h.1
  have heq : (fun n => downKer k (v n)) =ᶠ[atTop]
      (fun n => (passLaw k .right (nearWall ⟨y.2.bottom, (w n).steps⟩ (a n)).flip).map
        (mapCurve (v n).1)) := by
    filter_upwards [hev] with n hn
    unfold downKer
    rw [hn]
    rfl
  intro f hf hC
  refine (hmain f hf hC).congr' ?_
  exact heq.mono fun n hn => (congrArg (fun m : Measure Curve => ∫ x, f x ∂m) hn).symm

end IGBlueprint.Lib.N8_4
