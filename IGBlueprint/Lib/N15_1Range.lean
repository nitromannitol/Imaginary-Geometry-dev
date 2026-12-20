import IGBlueprint.Lib.N15_1Arcs
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N6_3Iso
import InteractingSLE.Spec.Supplement.CounterflowRange
import InteractingSLE.Spec.Supplement.SB2KZero

/-!
# Node 15.1 (C): the counterflow path and the completed range

The counterflow `c = (X ω).path.map exchange` of `FrontierCase` has as finite points exactly the
completed counterflow range of IG I, Theorem 1.4, `counterflowCompletedRange (X ω).W`
(Leo's `tipSet_infinitySourceChart_top`).

* `finiteTrace_counterflow`: for a generated stage of infinite life with a continuous driver from
  `0`, `(a.path.map exchange).finiteTrace = counterflowCompletedRange a.W`.
* `walks_in_path`: in the setting of `FrontierCase K`, almost surely the counterflow's finite trace is
  the completed range, and both walks are the finite traces of simple chords lying in it (the first
  half of `BackwardsOn c L`, `BackwardsOn c R` on finite points).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

/-- **The finite points of the exchanged path are the completed counterflow range.** -/
theorem finiteTrace_counterflow {a : Stage} (hg : a.generated) (hl : a.life = ⊤)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) :
    (a.path.map exchange).finiteTrace = InteractingSLE.counterflowCompletedRange a.W := by
  have hgen : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hη : Continuous a.η := by
    have := hgen.2.1
    simp only [le_top, setOf_true] at this
    exact continuousOn_univ.1 this
  have hend0 : a.endPoint = pole := by simp [Stage.endPoint, hl]
  have hend : Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint) := by
    rw [hend0]; exact hg.2.2.2 hl
  have hcont := PathMeasurable.fromTime_continuousOn_of hη hend
  unfold Stage.path
  rw [N5_2.map_ofFun hcont N17_2Rev.continuous_exchange]
  unfold Curve.finiteTrace
  rw [N5_2.trace_ofFun (N17_2Rev.continuous_exchange.comp_continuousOn hcont)]
  unfold InteractingSLE.counterflowCompletedRange
  rw [InteractingSLE.Theorem14.CounterflowRange.tipSet_infinitySourceChart_top hgen hW hW0]
  ext z
  simp only [mem_preimage, mem_image, Function.comp_apply, mem_union, mem_setOf_eq,
    mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    by_cases h1 : u < 1
    · have e : a.fromTime u = pt (a.η (u / (1 - u)).toNNReal) := by simp [Stage.fromTime, h1]
      rw [e] at he
      by_cases h0 : a.η (u / (1 - u)).toNNReal = 0
      · rw [h0, N6_3.exchange_zero] at he
        exact absurd he.symm (OnePoint.coe_ne_infty _)
      · rw [N6_3.exchange_pt h0] at he
        exact Or.inl ⟨_, h0, (OnePoint.coe_injective he).symm⟩
    · have e : a.fromTime u = pole := by simp [Stage.fromTime, h1, hend0]
      rw [e, N6_3.exchange_pole] at he
      exact Or.inr (OnePoint.coe_injective he).symm
  · rintro (⟨t, h0, rfl⟩ | rfl)
    · have ht : (0 : ℝ) ≤ t := t.2
      set v : ℝ := t / (1 + t) with hv
      have h1 : 0 < 1 + (t : ℝ) := by linarith
      have hv0 : 0 ≤ v := div_nonneg ht h1.le
      have hv1 : v < 1 := by rw [hv, div_lt_one h1]; linarith
      have hr : v / (1 - v) = t := by rw [hv]; field_simp; ring
      refine ⟨v, ⟨hv0, hv1.le⟩, ?_⟩
      have e : a.fromTime v = pt (a.η t) := by
        simp only [Stage.fromTime, hv1, ite_true, hr, Real.toNNReal_coe]
      rw [e, N6_3.exchange_pt h0]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have e : a.fromTime 1 = pole := by simp [Stage.fromTime, hend0]
      rw [e, N6_3.exchange_pole]

/-- **The walks lie in the counterflow path.** In the setting of `FrontierCase K`, almost surely the
finite trace of `c = (X ω).path.map exchange` is the completed range, and the walks are the finite
traces of simple chords from `0` to `pole` inside it. -/
theorem walks_in_path {K : ℝ} (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω ∂P, ∃ L R : Curve,
      L.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
      R.finiteTrace = boundaryWalkSet (dual K) b E .right ω ∧
      L.Simple ∧ R.Simple ∧ halfChord L ∧ halfChord R ∧
      ((X ω).path.map exchange).finiteTrace =
        InteractingSLE.counterflowCompletedRange (fun t => (X ω).W t) ∧
      L.finiteTrace ⊆ ((X ω).path.map exchange).finiteTrace ∧
      R.finiteTrace ⊆ ((X ω).path.map exchange).finiteTrace := by
  have hcf' := hcf
  obtain ⟨_, _, _, _, _, hfl⟩ := hcf'
  filter_upwards [walk_chords hK P b h X E hb hgff hcf hlife hE,
    walks_in_range hK P b h X E hb hgff hcf hlife hE, hlife,
    InteractingSLE.Theorem14.SB.Lv.ae_continuousOn_of_isFlowLineDriver hfl] with ω hch hin hl hW
  obtain ⟨L, R, hL, hR, hLs, hRs, hLc, hRc, -⟩ := hch
  have hWc : Continuous fun t => (X ω).W t := by
    have := hW.1
    rw [hl.1] at this
    simp only [ENNReal.coe_lt_top, setOf_true] at this
    exact continuousOn_univ.1 this
  have hc := finiteTrace_counterflow hl.2 hl.1 hWc hW.2
  refine ⟨L, R, hL, hR, hLs, hRs, hLc, hRc, hc, ?_, ?_⟩
  · rw [hL, hc]; exact hin.2.1
  · rw [hR, hc]; exact hin.1.1

end IGBlueprint.Lib.N15_1
