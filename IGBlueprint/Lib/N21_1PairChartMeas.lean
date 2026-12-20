import IGBlueprint.Lib.N21_1PairChartCausal
import InteractingSLE.Spec.Sec7.ContinuityProb3Coding

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.SW

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {w : ℝ≥0 → Ω → ℝ} {p : Prm}

/-- The frozen canonical inverse clock is measurable in the sample, by
reading its sublevel events from the strictly increasing chart clock. -/
theorem measurable_chartInverse (hwm : ∀ t, Measurable (w t)) (hwc : ∀ ω,Continuous (w · ω))
    (hε : 0<p.ε) (hεπ : p.ε<π) (T : ℝ≥0) (r : ℝ) :
    Measurable fun ω => max 0 (min (T:ℝ) (invClock (up 1 p.ε (y0 p w ω) (rp w ω)) T r)) := by
  let F : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hw : StronglyAdapted F w := fun t => (hwm t).stronglyMeasurable
  apply measurable_of_Iic
  intro s
  by_cases hs : s<0
  · have he : (fun ω => max 0 (min (T:ℝ) (invClock (up 1 p.ε (y0 p w ω) (rp w ω)) T r))) ⁻¹' Iic s=∅ := by
      ext ω
      simp only [mem_preimage,mem_Iic,max_le_iff,mem_empty_iff_false,not_le.2 hs,false_and]
    rw [he]
    exact MeasurableSet.empty
  by_cases hsT : (T:ℝ) ≤ s
  · have he : (fun ω => max 0 (min (T:ℝ) (invClock (up 1 p.ε (y0 p w ω) (rp w ω)) T r))) ⁻¹' Iic s=univ := by
      ext ω
      simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
      exact max_le (not_lt.1 hs) ((min_le_left _ _).trans hsT)
    rw [he]
    exact MeasurableSet.univ
  have hmi : s∈Icc 0 (T:ℝ) := ⟨not_lt.1 hs,(lt_of_not_ge hsT).le⟩
  have he : (fun ω => max 0 (min (T:ℝ) (invClock (up 1 p.ε (y0 p w ω) (rp w ω)) T r))) ⁻¹' Iic s=
      {ω | r ≤ ut p (fun _ => 1) w s.toNNReal ω} := by
    ext ω
    simp only [mem_preimage,mem_Iic,max_le_iff,not_lt.1 hs,true_and,min_le_iff,hsT,false_or,mem_setOf_eq]
    let u := up 1 p.ε (y0 p w ω) (rp w ω)
    have hc : ContinuousOn u (Icc 0 (T:ℝ)) := fun t ht =>
      (hasDerivWithinAt_up (continuous_rp hwc ω) hε hεπ T.2 ht).continuousWithinAt
    have hm : StrictMonoOn u (Icc 0 (T:ℝ)) := (up_strictMonoOn (A0 := 1) (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ one_pos).mono Icc_subset_Ici_self
    change invClock u T r ≤ s ↔ r ≤ u (s.toNNReal:ℝ)
    rw [Real.coe_toNNReal _ hmi.1]
    have he : invClock u T (u s)=s := invClock_clock T.2 hc hm up_zero hmi
    calc
      invClock u T r ≤ s ↔ invClock u T r ≤ invClock u T (u s) := by rw [he]
      _ ↔ r ≤ u s := (strictMono_invClock T.2 hc hm up_zero).le_iff_le
  rw [he]
  exact measurableSet_le measurable_const (measurable_ut hw hwc measurable_const hε hεπ s.toNNReal)

/-- The canonical chordal driver read at any fixed chordal time is a
measurable function of the original continuous driver experiment. -/
theorem measurable_chD (hwm : ∀ t, Measurable (w t)) (hwc : ∀ ω,Continuous (w · ω))
    (hε : 0<p.ε) (hεπ : p.ε<π) (T : ℝ≥0) (r : ℝ) :
    Measurable fun ω => chD 1 p.ε (y0 p w ω) (rp w ω) T r := by
  let F : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hw : StronglyAdapted F w := fun t => (hwm t).stronglyMeasurable
  let s (ω : Ω) := max 0 (min (T:ℝ) (invClock (up 1 p.ε (y0 p w ω) (rp w ω)) T r))
  have hs : Measurable s := measurable_chartInverse hwm hwc hε hεπ T r
  have ht : Measurable fun ω => (s ω).toNNReal := continuous_real_toNNReal.measurable.comp hs
  have hpair := ht.prodMk measurable_id
  have hA := (measurable_uncurry_of_continuous_of_measurable (continuous_At (p := p) (a0 := fun _ => 1) hwc hε hεπ)
    (fun t => measurable_At hw hwc measurable_const hε hεπ t)).comp hpair
  have hZ := (measurable_uncurry_of_continuous_of_measurable (continuous_Zt (p := p) hwc hε hεπ)
    (fun t => measurable_Zt hw hwc hε hεπ t)).comp hpair
  have hC := (measurable_uncurry_of_continuous_of_measurable (continuous_Ct (p := p) (a0 := fun _ => 1) hwc hε hεπ)
    (fun t => measurable_Ct hw hwc measurable_const hε hεπ t)).comp hpair
  have he : (fun ω => chD 1 p.ε (y0 p w ω) (rp w ω) T r)=
      fun ω => At p (fun _ => 1) w (s ω).toNNReal ω * Zt p w (s ω).toNNReal ω + Ct p (fun _ => 1) w (s ω).toNNReal ω := by
    funext ω
    unfold At Zt Ct chD
    rw [Real.coe_toNNReal _ (le_max_left _ _)]
  rw [he]
  exact (hA.mul hZ).add hC

end IGBlueprint.Lib.N21_1Pair
