import IGBlueprint.Lib.N4_6LandingStop

/-! # Node 11.1, `Step`: the first visit of a closed set as a stopping time

`visit F N a` is the first alive visit of the closed set `F` by the curve of `a`, capped at `N`: the limit of the
first times at which the distance to `F` is below `1/(n+1)`. For the empty set the distance is zero by
convention and nothing is claimed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpMar

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N4_6LandingStop
open InteractingSLE.Coupling (hitBelow hitBelow_le le_hitBelow)

/-- The distance of the curve to the set. -/
def gap (F : Set ℂ) (a : Stage) (t : ℝ≥0) : ℝ := Metric.infDist (a.η t) F

def visitE (F : Set ℂ) (a : Stage) : ℝ≥0∞ := ⨆ n : ℕ, (hitBelow (gap F a) a.life (1/((n : ℝ)+1)) : ℝ≥0∞)

/-- The first visit, capped at `N`. -/
def visit (F : Set ℂ) (N : ℝ≥0) (a : Stage) : ℝ≥0 := (min (visitE F a) N).toNNReal

theorem coe_visit (F : Set ℂ) (N : ℝ≥0) (a : Stage) : (visit F N a : ℝ≥0∞) = min (visitE F a) N :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem visit_le (F : Set ℂ) (N : ℝ≥0) (a : Stage) : visit F N a ≤ N := by
  rw [← ENNReal.coe_le_coe, coe_visit]
  exact min_le_right _ _

theorem visitE_eq {F : Set ℂ} (hF : IsClosed F) {a : Stage} (hη : Continuous a.η) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hit : a.η t ∈ F) (hbef : ∀ u < t, a.η u ∉ F) : visitE F a = t := by
  have hf : Continuous (gap F a) := (Metric.continuous_infDist_pt F).comp hη
  have hpos (s : ℝ≥0) (hs : s < t) : 0 < gap F a s :=
    (hF.notMem_iff_infDist_pos ⟨_, hit⟩).1 (hbef s hs)
  apply le_antisymm
  · exact iSup_le fun n => hitBelow_le ht (by
      change gap F a t < _
      rw [gap, Metric.infDist_zero_of_mem hit]
      positivity)
  · by_contra hn
    obtain ⟨s, hs, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_of_not_ge hn)
    have hst : s < t := ENNReal.coe_lt_coe.1 hs'
    obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨bot_le, bot_le⟩⟩ (hf.continuousOn (s := Icc 0 s))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos r (hr.2.trans_lt hst))
    have hle : (s : ℝ≥0∞) ≤ hitBelow (gap F a) a.life (1/((n : ℝ)+1)) := by
      apply le_hitBelow
      intro x hx hfx
      by_contra hxs
      exact (not_lt_of_ge (hn.le.trans (hm (show x ∈ Icc 0 s from ⟨bot_le, (lt_of_not_ge hxs).le⟩)))) hfx
    exact hs.not_ge (hle.trans (le_iSup (fun n : ℕ => (hitBelow (gap F a) a.life (1/((n : ℝ)+1)) : ℝ≥0∞)) n))

theorem visit_eq {F : Set ℂ} (hF : IsClosed F) {a : Stage} (hη : Continuous a.η) {t N : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hit : a.η t ∈ F) (hbef : ∀ u < t, a.η u ∉ F) (htN : t ≤ N) :
    visit F N a = t := by
  rw [← ENNReal.coe_inj, coe_visit, visitE_eq hF hη ht hit hbef, min_eq_left (ENNReal.coe_le_coe.2 htN)]

section Coupled

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The curve is a killed-past process. -/
theorem adaptedBefore_gap (hκ : 0 < κ) (hw : w.ordered)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (F : Set ℂ) :
    AdaptedBefore (drivingFiltration P hX) ζ (fun t ω => gap F (stageOfC w W VL VR ζ ω) t) := by
  let A := stageOfC w W VL VR ζ
  have hgen := ae_stageOfC_gen hκ hw hC
  obtain ⟨hWa, hLa, hRa⟩ := adapted_stage hκ hC hX
  have hd : Measurable fun z : ℂ => Metric.infDist z F := (Metric.continuous_infDist_pt F).measurable
  intro t E hE
  let D : Set Stage := {a | (t : ℝ≥0∞) < a.life ∧ Metric.infDist (LP.traceAt t a.W) F ∈ E}
  have hD : PastMeasurable w t D := by
    apply Supp8.Q3Stop.measurableSet_killedDrivingSigma_path
      (S := {v : ℝ≥0 → ℝ | Metric.infDist (LP.traceAt t v) F ∈ E})
    · exact hE.preimage (hd.comp (LP.measurable_traceAt t))
    · intro v v' he
      simp only [mem_setOf_eq, LP.traceAt_congr he]
  have hpre : MeasurableSet[drivingFiltration P hX t] (A ⁻¹' D) := measurableSet_of_past hWa hLa hRa hD
  have hζ : Measurable ζ := Sec2.Assembly.measurable_lifetime hC.1.2.1
  have hη : Measurable (fun ω => gap F (A ω) t) :=
    hd.comp ((PathMeasurable.measurable_eta_at t).comp (measurable_stageOfC hC))
  have hm : MeasurableSet {ω | (t : ℝ≥0∞) < ζ ω ∧ gap F (A ω) t ∈ E} :=
    (measurableSet_lt measurable_const hζ).inter (hE.preimage hη)
  refine InteractingSLE.Restart.Aux54.measurableSet_usualAugmentation_of_ae_eq hm
    ((drivingFiltration P hX).le t _ hpre) hpre ?_
  filter_upwards [hgen] with ω hG
  apply propext
  change ((t : ℝ≥0∞) < ζ ω ∧ Metric.infDist ((A ω).η t) F ∈ E) ↔
    ((t : ℝ≥0∞) < (A ω).life ∧ Metric.infDist (LP.traceAt t (A ω).W) F ∈ E)
  refine and_congr_right fun ht => ?_
  rw [LP.traceAt_eq_of_isGeneratingTrace (generated_of_mem hG).1 hG.1.1.1.continuousOn hG.1.2.1 ht]

/-- **The capped first visit is a stopping time.** -/
theorem isStoppingTime_visit (hκ : 0 < κ) (hw : w.ordered)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (F : Set ℂ) (N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (visit F N (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0) := by
  let A := stageOfC w W VL VR ζ
  let D := drivingFiltration P hX
  have hright : D.IsRightContinuous := by unfold D drivingFiltration; infer_instance
  have hada : AdaptedBefore D ζ (fun t ω => gap F (A ω) t) := adaptedBefore_gap hκ hw hC hX F
  have hdc (ω : Ω) : ContinuousOn (gap F (A ω)) {t | (t : ℝ≥0∞) < ζ ω} := by
    have hη : Continuous (A ω).η := StageLaw.continuous_creg _
    exact ((Metric.continuous_infDist_pt F).comp hη).continuousOn
  have hst (n : ℕ) : IsStoppingTime D (fun ω => (hitBelow (gap F (A ω)) (ζ ω) (1/((n : ℝ)+1)) : ℝ≥0∞)) :=
    InteractingSLE.Restart.FlowStopIdentCMI.isStoppingTime_scalar_hitBelow hada hdc _
  have h := (N4_5ZP.isStoppingTime_iSup hst).min_const N
  convert h using 1
  funext ω
  exact coe_visit F N (A ω)

end Coupled

end IGBlueprint.Lib.N11_1FinStpMar
