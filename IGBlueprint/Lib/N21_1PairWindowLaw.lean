import IGBlueprint.Lib.N21_1PairWindowEvent
import IGBlueprint.Lib.N21_1PairChartWindow

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.RadSew
open InteractingSLE.Sec7.RandRestart

/-- The Borel certificate holds at the initial time of every arbitrary
ordered radial word, by the local finite-lifetime chart theorem. -/
theorem ae_wordWindowEvent {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    (T : ℝ≥0) (x : ℝ) : ∀ᵐ r ∂radial q μ a,wordWindowEvent a.data.length T x r := by
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr
    have hz := hr.2.2 hk
    simp [wordWindowEvent,decodeRadial,encodeRadial,hz]
  obtain ⟨P,hP,F,X,hX,hXc,hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  letI : IsProbabilityMeasure P := hP
  rw [← hL]
  apply (ae_map_iff hX.2.1.aemeasurable (measurableSet_setOfPred.2 (measurable_wordWindowEvent a.data.length T x))).2
  let G := (toMeasurable P {ω | ¬(X ω).solves q μ a (codeNoise · ω)})ᶜ
  have hnull : P (Gᶜ)=0 := by
    simp only [G,compl_compl,measure_toMeasurable]
    exact ae_iff.1 hX.2.2.2.2
  have hPG : ∀ᵐ ω ∂P,ω∈G := by
    rw [ae_iff]
    exact hnull
  have hG : MeasurableSet[usualAugmentation F P 0] G :=
    (Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable _ _) (by simpa only [G,compl_compl] using hnull) 0).compl
  have hsol (ω) (hω : ω∈G) : (X ω).solves q μ a (codeNoise · ω) := by
    by_contra hbad
    exact hω (subset_toMeasurable _ _ hbad)
  let w := continuedRadialDriver q μ X codeNoise
  let v (ω) (r : ℝ) := (X ω).W r.toNNReal
  have hv (ω) : Continuous (v ω) := (hXc ω).1.comp continuous_real_toNNReal
  have hw (ω) : Continuous (rp w ω) := continuous_rp (continuous_continuedRadialDriver (fun ω => (hXc ω).1) continuous_codeNoise) ω
  have hinit (ω) (hω : ω∈G) := radial_initial_state (hsol ω hω) (codeNoise_zero ω)
  have he (ω) (hT : (T:ℝ≥0∞)<(X ω).life) : EqOn (rp w ω) (v ω) (Icc 0 (T:ℝ)) := by
    intro r hr
    exact continuedRadialDriver_eq ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hT.le)
  have hAll (k : ℤ) (n : ℕ) : ∀ᵐ ω ∂P,ω∈G → (T:ℝ≥0∞)<(X ω).life →
      (∀ i : a.Idx,AvoidsMod x ((X ω).V i.val 0)) →
      let p := wordWindowPrm x k n
      let y := x-(X ω).W 0-2*π*k
      (∀ t∈Icc 0 (T:ℝ),Yp p.ε y (v ω) t∈Icc (4*p.ε) (2*π-4*p.ε)) →
      FinCond (fun t : ℝ≥0 => chD 1 p.ε y (v ω) T t) (ENNReal.ofReal (up 1 p.ε y (v ω) T)) := by
    let p := wordWindowPrm x k n
    let y := x-a.w-2*π*k
    have hε := wordWindowPrm_pos x k n
    have hε4 := wordWindowPrm_bound x k n
    have hεπ : p.ε<π := by linarith [hε4,Real.pi_pos]
    by_cases hav : ∀ i : a.Idx,AvoidsMod x (a.v i)
    · by_cases hy : y∈Icc (4*p.ε) (2*π-4*p.ε)
      · have hgap (i : a.Idx) : a.gap i≠y := by
          intro hh
          apply hav i (k+a.turns i)
          simp only [CircleWord.gap,CircleWord.offset,y] at hh
          push_cast
          linarith
        have hXa : Adapted (usualAugmentation F P) (fun t ω => (X ω).past t) :=
          fun t => (hX.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
        have hcap : 0<T+1 := by positivity
        have hlocal := ae_chart_window_word hq hk (Ito.isFilteredBrownianReal_usualAugmentation hX.2.2.1)
          continuous_codeNoise codeNoise_zero hXa hXc hG hPG hsol p hε hε4 hy hgap hcap
        filter_upwards [hlocal] with ω hω
        dsimp only
        intro hωG hT _havoid hInside
        have hyw : y0 p w ω=y := by
          change x-w 0 ω-2*π*k=y
          have hw0 : w 0 ω=(X ω).W 0 := continuedRadialDriver_eq zero_le
          rw [hw0,(hinit ω hωG).1]
        have hyv : x-(X ω).W 0-2*π*k=y := by rw [(hinit ω hωG).1]
        rw [hyv] at hInside ⊢
        have hpar := chart_parameters_congr (A := 1) (y := y) (hw ω) (hv ω) hε hεπ T.2 (he ω hT)
        have hI : ∀ t∈Icc 0 (T:ℝ),Yp p.ε (y0 p w ω) (rp w ω) t∈Icc (4*p.ε) (2*π-4*p.ε) := by
          intro t ht
          rw [hyw,hpar.1 ht]
          exact hInside t ht
        have hTc : (T:ℝ)<(T+1:ℝ≥0) := by push_cast;linarith
        obtain ⟨η,hη,hηc⟩ := hω T T.2 hTc (by simpa only [ENNReal.ofReal_coe_nnreal] using hT) hI
        rw [hyw] at hη hηc
        change IsLoewnerTraceLT (chD 1 p.ε y (rp w ω) T) (up 1 p.ε y (rp w ω) T) η at hη
        change ContinuousOn η (Icc 0 (up 1 p.ε y (rp w ω) T)) at hηc
        have hD : chD 1 p.ε y (rp w ω) T=chD 1 p.ε y (v ω) T :=
          chart_driver_congr (hw ω) (hv ω) hε hεπ one_pos T.2 (he ω hT)
        have hu : up 1 p.ε y (rp w ω) T=up 1 p.ε y (v ω) T := hpar.2.2.2.2 (right_mem_Icc.2 T.2)
        rw [hD,hu] at hη
        rw [hu] at hηc
        exact (finCond_real_trace_iff (chart_driver_continuous (hv ω) hε hεπ T.2)
          (chart_driver_zero (hv ω) hε hεπ T.2) (up_nonneg (hv ω) hε hεπ one_pos T.2)).2 ⟨η,hη,hηc⟩
      · exact ae_of_all _ fun ω hω _ _ => by
          dsimp only
          intro hin
          exfalso
          apply hy
          have h0 := hin 0 (left_mem_Icc.2 T.2)
          rw [Yp_zero (hv ω) hε hεπ,(hinit ω hω).1] at h0
          exact h0
    · exact ae_of_all _ fun ω hω _ havoid => by
        dsimp only
        intro _
        exfalso
        apply hav
        intro i
        simpa only [(hinit ω hω).2 i] using havoid i
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => hAll k n,hPG] with ω hh hω
  unfold wordWindowEvent
  simp only [decodeRadial_encode (hXc ω)]
  exact fun hT hav k n => hh k n hω hT hav

end IGBlueprint.Lib.N21_1Pair
