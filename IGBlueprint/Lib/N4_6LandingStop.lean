import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N4_5ZP
import InteractingSLE.Spec.Supplement.Q3StopK2
import InteractingSLE.Spec.Restart.FlowStopIdentCMIConvXExit

/-! A landing at the end of a real-avoiding interval is a countable-family
stopping time. The continuous trace reader is adapted before the lifetime; the
first zero of its distance to the real line after a fixed rational time is
obtained by increasingly small open-level stops. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6LandingStop

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.StageMarkov
open InteractingSLE.Coupling (hitBelow hitBelow_le le_hitBelow)

section Coupled
variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- Canonical stages of an optional hull coupling belong almost surely to the
Borel generating-stage carrier. -/
theorem ae_stageOfC_gen (hκ : 0 < κ) (hw : w.ordered)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∀ᵐ ω ∂P, stageOfC w W VL VR ζ ω ∈ Gen :=
  ae_of_ae_map ((measurable_stageOfC hC).prodMk hC.2.1).aemeasurable
    (ae_gen_of_coupled (isCoupledLaw_of_coupling hκ hw hC))

/-- The imaginary part of the trace is a killed-past process. -/
theorem adaptedBefore_tip_im (hκ : 0 < κ) (hw : w.ordered)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) :
    AdaptedBefore (drivingFiltration P hX) ζ (fun t ω => ((stageOfC w W VL VR ζ ω).η t).im) := by
  let A := stageOfC w W VL VR ζ
  have hgen := ae_stageOfC_gen hκ hw hC
  obtain ⟨hWa,hLa,hRa⟩ := adapted_stage hκ hC hX
  intro t E hE
  let D : Set Stage := {a | (t : ℝ≥0∞) < a.life ∧ (LP.traceAt t a.W).im ∈ E}
  have hD : PastMeasurable w t D := by
    apply Supp8.Q3Stop.measurableSet_killedDrivingSigma_path
      (S := {v : ℝ≥0 → ℝ | (LP.traceAt t v).im ∈ E})
    · exact hE.preimage (Complex.continuous_im.measurable.comp (LP.measurable_traceAt t))
    · intro v v' he
      simp only [mem_setOf_eq,LP.traceAt_congr he]
  have hpre : MeasurableSet[drivingFiltration P hX t] (A ⁻¹' D) := measurableSet_of_past hWa hLa hRa hD
  have hζ : Measurable ζ := Sec2.Assembly.measurable_lifetime hC.1.2.1
  have hη : Measurable (fun ω => ((A ω).η t).im) :=
    Complex.continuous_im.measurable.comp ((PathMeasurable.measurable_eta_at t).comp (measurable_stageOfC hC))
  have hm : MeasurableSet {ω | (t : ℝ≥0∞) < ζ ω ∧ ((A ω).η t).im ∈ E} :=
    (measurableSet_lt measurable_const hζ).inter (hE.preimage hη)
  refine InteractingSLE.Restart.Aux54.measurableSet_usualAugmentation_of_ae_eq hm
    ((drivingFiltration P hX).le t _ hpre) hpre ?_
  filter_upwards [hgen] with ω hG
  apply propext
  change ((t : ℝ≥0∞) < ζ ω ∧ ((A ω).η t).im ∈ E) ↔
    ((t : ℝ≥0∞) < (A ω).life ∧ (LP.traceAt t (A ω).W).im ∈ E)
  refine and_congr_right fun ht => ?_
  rw [LP.traceAt_eq_of_isGeneratingTrace (generated_of_mem hG).1 hG.1.1.1.continuousOn hG.1.2.1 ht]

end Coupled

/-- A continuous penalty enforces that the real contact occur after the fixed
threshold time `q`. It is positive at all times before that threshold. -/
def landCost (a : Stage) (q : ℝ≥0) (t : ℝ≥0) : ℝ :=
  |(a.η t).im| + max ((q : ℝ)-t) 0

def landingStopE (a : Stage) (q : ℝ≥0) : ℝ≥0∞ :=
  ⨆ n : ℕ, (hitBelow (landCost a q) a.life (1/((n : ℝ)+1)) : ℝ≥0∞)

def landingStopN (a : Stage) (q N : ℝ≥0) : ℝ≥0 := (min (landingStopE a q) N).toNNReal

theorem coe_landingStopN (a : Stage) (q N : ℝ≥0) :
    (landingStopN a q N : ℝ≥0∞) = min (landingStopE a q) N :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

/-- At the right endpoint of a real-avoiding interval, any interior threshold
selects that very endpoint as the increasing limit of open-level hitting stops. -/
theorem landingStopE_eq {a : Stage} (hg : a.generated) {u q t : ℝ≥0}
    (hUq : u < q) (hqt : q < t) (ht : (t : ℝ≥0∞) < a.life) (hreal : (a.η t).im = 0)
    (havoid : ∀ r ∈ Ioo u t, (a.η r).im ≠ 0) : landingStopE a q = t := by
  let f := landCost a q
  have hf : Continuous f := by
    unfold f landCost
    exact (continuous_abs.comp (Complex.continuous_im.comp (N2_5.continuous_eta_of_generated hg))).add
      ((continuous_const.sub NNReal.continuous_coe).max continuous_const)
  have hzero : f t = 0 := by
    unfold f landCost
    rw [hreal,abs_zero,max_eq_right (sub_nonpos.2 (NNReal.coe_le_coe.2 hqt.le)),zero_add]
  have hpos (s : ℝ≥0) (hs : s < t) : 0 < f s := by
    unfold f landCost
    by_cases hsq : s < q
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (lt_max_of_lt_left (sub_pos.2 (NNReal.coe_lt_coe.2 hsq)))
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 (havoid s ⟨hUq.trans_le (le_of_not_gt hsq),hs⟩)) (le_max_right _ _)
  apply le_antisymm
  · exact iSup_le fun n => hitBelow_le ht (by change f t < _; rw [hzero]; positivity)
  · by_contra hn
    obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_of_not_ge hn)
    have hst : s < t := ENNReal.coe_lt_coe.1 hs'
    obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,⟨bot_le,bot_le⟩⟩ hf.continuousOn
    have hmin : 0 < f r := hpos r (hr.2.trans_lt hst)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hmin
    have hle : (s : ℝ≥0∞) ≤ hitBelow f a.life (1/((n : ℝ)+1)) := by
      apply le_hitBelow
      intro x hx hfx
      by_contra hxs
      have hx' : x ∈ Icc 0 s := ⟨bot_le,(lt_of_not_ge hxs).le⟩
      exact (not_lt_of_ge (hn.le.trans (hm hx'))) hfx
    exact hs.not_ge (hle.trans (le_iSup (fun n : ℕ => (hitBelow f a.life (1/((n : ℝ)+1)) : ℝ≥0∞)) n))

/-- A finite deterministic cap after the actual landing preserves that landing. -/
theorem landingStopN_eq {a : Stage} (hg : a.generated) {u q t N : ℝ≥0}
    (hUq : u < q) (hqt : q < t) (ht : (t : ℝ≥0∞) < a.life) (hreal : (a.η t).im = 0)
    (havoid : ∀ r ∈ Ioo u t, (a.η r).im ≠ 0) (htN : t ≤ N) : landingStopN a q N = t := by
  rw [← ENNReal.coe_inj,coe_landingStopN,landingStopE_eq hg hUq hqt ht hreal havoid,min_eq_left (ENNReal.coe_le_coe.2 htN)]

section Stop
variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The capped first real contact after a fixed threshold is a stopping time. -/
theorem isStoppingTime_landingStopN (hκ : 0 < κ) (hw : w.ordered)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (q N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (landingStopN (stageOfC w W VL VR ζ ω) q N : WithTop ℝ≥0) := by
  let A := stageOfC w W VL VR ζ
  let D := drivingFiltration P hX
  have hright : D.IsRightContinuous := by unfold D drivingFiltration; infer_instance
  have htip := adaptedBefore_tip_im hκ hw hC hX
  have hada : AdaptedBefore D ζ (fun t ω => landCost (A ω) q t) := by
    intro t E hE
    exact htip t ((fun x : ℝ => |x|+max ((q : ℝ)-t) 0) ⁻¹' E)
      (hE.preimage ((continuous_abs.add continuous_const).measurable))
  have hdc (ω : Ω) : ContinuousOn (landCost (A ω) q) {t | (t : ℝ≥0∞) < ζ ω} := by
    have hη : Continuous (A ω).η := StageLaw.continuous_creg _
    unfold landCost
    exact (((continuous_abs.comp (Complex.continuous_im.comp hη)).add
      ((continuous_const.sub NNReal.continuous_coe).max continuous_const))).continuousOn
  have hst (n : ℕ) : IsStoppingTime D (fun ω => (hitBelow (landCost (A ω) q) (ζ ω) (1/((n : ℝ)+1)) : ℝ≥0∞)) :=
    InteractingSLE.Restart.FlowStopIdentCMI.isStoppingTime_scalar_hitBelow hada hdc _
  have h := (N4_5ZP.isStoppingTime_iSup hst).min_const N
  convert h using 1
  funext ω
  exact coe_landingStopN (A ω) q N

end Stop
end IGBlueprint.Lib.N4_6LandingStop
