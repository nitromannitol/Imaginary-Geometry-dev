import IGBlueprint.Lib.N21_1PairChartMeas
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1PairTraceCover

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.SW
open InteractingSLE.Sec7.RandRestart

/-- The canonical chordal driver is continuous at the clipped endpoints
as well as throughout the chart. -/
theorem chart_driver_continuous {w : ℝ → ℝ} (hw : Continuous w) {ε y : ℝ}
    (hε : 0<ε) (hεπ : ε<π) {T : ℝ} (hT : 0≤T) : Continuous (chD 1 ε y w T) := by
  let u := up 1 ε y w
  have huc : ContinuousOn u (Icc 0 T) := fun r hr => (hasDerivWithinAt_up hw hε hεπ hT hr).continuousWithinAt
  have hum : StrictMonoOn u (Icc 0 T) := (up_strictMonoOn hw hε hεπ one_pos).mono Icc_subset_Ici_self
  let s (r : ℝ) := max 0 (min T (invClock u T r))
  have hs : Continuous s := continuous_const.max (continuous_const.min (continuous_invClock hT huc hum up_zero))
  have hsi (r : ℝ) : s r∈Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have ha := continuousOn_Ap (A0 := 1) (y0 := y) hw hε hεπ hT
  have hz := continuousOn_Zp (y0 := y) hw hε hεπ hT
  have hc : ContinuousOn (Cp 1 ε y w) (Icc 0 T) := fun r hr =>
    (hasDerivWithinAt_Cp hw hε hεπ hT hr).continuousWithinAt
  exact ((ha.mul hz).add hc).comp_continuous hs hsi

theorem chart_driver_zero {w : ℝ → ℝ} (hw : Continuous w) {ε y : ℝ}
    (hε : 0<ε) (hεπ : ε<π) {T : ℝ} (hT : 0≤T) : chD 1 ε y w T 0=0 := by
  let u := up 1 ε y w
  have huc : ContinuousOn u (Icc 0 T) := fun r hr => (hasDerivWithinAt_up hw hε hεπ hT hr).continuousWithinAt
  have hum : StrictMonoOn u (Icc 0 T) := (up_strictMonoOn hw hε hεπ one_pos).mono Icc_subset_Ici_self
  have he : invClock u T 0=0 := by
    calc
      invClock u T 0=invClock u T (u 0) := congrArg (invClock u T) (show u 0=0 from up_zero).symm
      _=0 := invClock_clock hT huc hum up_zero (left_mem_Icc.2 hT)
  change Ap 1 ε y w (max 0 (min T (invClock u T 0))) * Zp ε y w (max 0 (min T (invClock u T 0))) +
    Cp 1 ε y w (max 0 (min T (invClock u T 0)))=0
  rw [he,min_eq_right hT,max_self,Ap_zero,Cp_zero]
  ring

/-- Finite Borel trace coding is exactly the existence of the continuous
real-clock trace on the closed finite interval. -/
theorem finCond_real_trace_iff {D : ℝ → ℝ} (hD : Continuous D) (hD0 : D 0=0) {S : ℝ} (hS : 0≤S) :
    FinCond (fun t : ℝ≥0 => D t) (ENNReal.ofReal S) ↔
      ∃ η : ℝ → ℂ, IsLoewnerTraceLT D S η ∧ ContinuousOn η (Icc 0 S) := by
  let d : ℝ≥0 → ℝ := fun t => D t
  have hd : Continuous d := hD.comp NNReal.continuous_coe
  have hd0 : d 0=0 := hD0
  rw [finCond_iff hd hd0 (fun _ _ => rfl),← InteractingSLE.Sec7.Coding.exists_isGeneratingTrace_iff_traceCond hd hd0 ENNReal.ofReal_ne_top]
  have hle (t : ℝ≥0) : (t:ℝ≥0∞)≤ENNReal.ofReal S ↔ (t:ℝ)≤S := by
    change (t:ℝ≥0∞)≤(S.toNNReal:ℝ≥0∞) ↔ _
    rw [ENNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ hS]
  have hlt (t : ℝ≥0) : (t:ℝ≥0∞)<ENNReal.ofReal S ↔ (t:ℝ)<S := by
    change (t:ℝ≥0∞)<(S.toNNReal:ℝ≥0∞) ↔ _
    rw [ENNReal.coe_lt_coe,← NNReal.coe_lt_coe,Real.coe_toNNReal _ hS]
  have hEq (t : ℝ) (ht : 0≤t) (htS : t<S) :
      QuantumZipper.fwdHull (fun s : ℝ => d s.toNNReal) t=QuantumZipper.fwdHull D t :=
    fwdHull_eq_of_eqOn ht htS fun r hr => by simp only [d,Real.coe_toNNReal _ hr.1]
  constructor
  · rintro ⟨η,hη⟩
    let γ (s : ℝ) := η s.toNNReal
    have hc : ContinuousOn γ (Icc 0 S) := hη.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
      (hle _).2 (by simpa only [Real.coe_toNNReal _ hs.1] using hs.2)
    refine ⟨γ,⟨by simpa only [γ,Real.toNNReal_zero] using hη.1,hc.mono Ico_subset_Icc_self,?_⟩,hc⟩
    intro t ht htS
    have hh := hη.2.2 t.toNNReal ((hlt _).2 (by simpa only [Real.coe_toNNReal _ ht] using htS))
    rw [Real.coe_toNNReal _ ht,hEq t ht htS,← image_toNNReal_Icc η ht] at hh
    have hA : IsCompact (γ '' Icc 0 t) := isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc le_rfl htS.le))
    exact (fillH_eq_iff_isFilling_of_isClosed hA.isBounded hA.isClosed ((QuantumZipper.fwdHull_mono).2 _)).1 hh
  · rintro ⟨η,hη,hc⟩
    refine ⟨fun t : ℝ≥0 => η t,by simpa using hη.1,hc.comp NNReal.continuous_coe.continuousOn
      (fun t ht => ⟨t.2,(hle t).1 ht⟩),fun t ht => ?_⟩
    have htS := (hlt t).1 ht
    rw [hEq t t.2 htS,image_coe_Icc_eq]
    have hA : IsCompact (η '' Icc 0 (t:ℝ)) := isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc le_rfl htS.le))
    exact (fillH_eq_iff_isFilling_of_isClosed hA.isBounded hA.isClosed ((QuantumZipper.fwdHull_mono).2 _)).2 (hη.2.2 t t.2 htS)

/-- The finite trace certificate on continuous sample paths has a
measurable event, with the horizon itself an observed chart clock. -/
theorem measurable_chart_finCond {Ω : Type} {mΩ : MeasurableSpace Ω} {w : ℝ≥0 → Ω → ℝ}
    (hwm : ∀ t,Measurable (w t)) (hwc : ∀ ω,Continuous (w · ω))
    {p : Prm} (hε : 0<p.ε) (hεπ : p.ε<π) (T : ℝ≥0) :
    Measurable fun ω => FinCond (fun t : ℝ≥0 => chD 1 p.ε (y0 p w ω) (rp w ω) T t)
      (ENNReal.ofReal (ut p (fun _ => 1) w T ω)) := by
  let F : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hw : StronglyAdapted F w := fun t => (hwm t).stronglyMeasurable
  have hd : Measurable (fun ω => fun t : ℝ≥0 => chD 1 p.ε (y0 p w ω) (rp w ω) T t) :=
    Measurable.of_eval fun t => measurable_chD hwm hwc hε hεπ T t
  have hu : Measurable (fun ω => ut p (fun _ => 1) w T ω) := measurable_ut hw hwc measurable_const hε hεπ T
  exact measurable_finCond.comp (hd.prodMk (ENNReal.measurable_ofReal.comp hu))

end IGBlueprint.Lib.N21_1Pair
