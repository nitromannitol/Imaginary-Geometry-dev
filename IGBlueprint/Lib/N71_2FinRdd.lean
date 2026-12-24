import IGBlueprint.Lib.N71_2FinRdc
import IGBlueprint.Lib.N35_4FinSew

/-!
# Node 71.2: the null tips of a radial law

`ae_start_tips`: for every ordered circle word the tips on a first short window, on which the driver moves
little, are null (the proof of `N35_4FinIni.ae_start`).  `ae_rest_tips`: the same after a fixed time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N35_4FinDet
open IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.RadSew

/-- The tips of the first window `[0,T]` are null, if the driver moves little. -/
def CleanT (T : ℝ≥0) (r : Radial) : Prop :=
  (T:ℝ≥0∞) < r.life → (∀ v : ℝ≥0, v ≤ T → |r.W v-r.W 0| < π/8) →
    (∀ u ≤ T, diskGenerated r.W u) ∧ DT T (radialTip r.W)

/-- **The window read in the disk.** -/
theorem tip_window {W : Angle} (hW : Continuous W) {p : Prm} (hε : 0 < p.ε) (hεπ : p.ε < π) {T : ℝ≥0}
    (hT : 0 < T) (hin : ∀ r ∈ Icc 0 (T:ℝ), Yp p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) r ∈
      Icc (4*p.ε) (2*π-4*p.ε)) {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT (chD 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T)
      (up 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T) η)
    (hηc : ContinuousOn η (Icc 0 (up 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T)))
    (hn : RT (up 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T) η) :
    (∀ r ≤ T, diskGenerated W r) ∧ DT T (radialTip W) := by
  let w : ℝ≥0 → Unit → ℝ := fun t _ => W t
  let g : ℝ≥0 → Unit → ℝ := fun _ _ => 0
  have hT' : (0:ℝ) < T := NNReal.coe_pos.2 hT
  have hA0 : IGBlueprint.Lib.ChartInst.a0F p w g () = 1 := by simp [IGBlueprint.Lib.ChartInst.a0F, IGBlueprint.Lib.ChartInst.aOf, g]
  have hcw := N23_1.canonical_window (p := p) (w := w) (g := g) (ω := ()) hW hε hεπ (hA0 ▸ one_pos) hT' hin
  rw [hA0] at hcw
  obtain ⟨hwin,h0,hcd,-,-⟩ := hcw
  set f : ℝ → ℝ := fun t => W t.toNNReal with hf
  set y := p.x-W 0-2*π*p.k with hy
  change SW.IsWindow W T (θp p.x p.ε y f) (Ap 1 p.ε y f) (Cp 1 p.ε y f) (up 1 p.ε y f) at hwin
  change SW.chordDriver (Ap 1 p.ε y f) (Cp 1 p.ε y f) (θp p.x p.ε y f) W (up 1 p.ε y f) T 0 = 0 at h0
  change SW.chordDriver (Ap 1 p.ε y f) (Cp 1 p.ε y f) (θp p.x p.ε y f) W (up 1 p.ε y f) T =
    chD 1 p.ε y f T at hcd
  rw [← hcd] at hη
  exact ⟨fun r hr => hwin.diskGenerated_of_window h0 hη hηc hT' (NNReal.coe_le_coe.2 hr),
    dt_of_window hwin h0 hη hηc hn⟩

theorem ae_start_tips (hTip : TipStep.{0}) {q μ : ℝ} (hq4 : 4 < q) {a : CircleWord} (ha : a.ordered) {T : ℝ≥0} (hT0 : 0 < T) (hTπ : (T:ℝ) ≤ π/16) :
    ∀ᵐ r ∂radial q μ a, CleanT T r := by
  have hq : 0 < q := by linarith
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr
    have h0 := hr.2.2 hk
    intro h
    rw [h0] at h
    exact absurd h not_lt_zero
  obtain ⟨P,hP,F,X,hX,hXc,hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  have : IsProbabilityMeasure P := hP
  rw [← hL]
  apply ae_radial_of_experiment hX.2.1 hXc
  let G := (toMeasurable P {ω | ¬(X ω).solves q μ a (codeNoise · ω)})ᶜ
  have hnull : P (Gᶜ)=0 := by
    simp only [G,compl_compl,measure_toMeasurable]
    exact ae_iff.1 hX.2.2.2.2
  have hPG : ∀ᵐ ω ∂P,ω∈G := by
    rw [ae_iff]
    exact hnull
  have hG : MeasurableSet[usualAugmentation F P 0] G :=
    (Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable _ _)
      (by simpa only [G,compl_compl] using hnull) 0).compl
  have hsol (ω) (hω : ω∈G) : (X ω).solves q μ a (codeNoise · ω) := by
    by_contra hbad
    exact hω (subset_toMeasurable _ _ hbad)
  let w := continuedRadialDriver q μ X codeNoise
  let v (ω) (r : ℝ) := (X ω).W r.toNNReal
  have hv (ω) : Continuous (v ω) := (hXc ω).1.comp continuous_real_toNNReal
  have hw (ω) : Continuous (rp w ω) :=
    continuous_rp (continuous_continuedRadialDriver (fun ω => (hXc ω).1) continuous_codeNoise) ω
  have hinit (ω) (hω : ω∈G) := radial_initial_state (hsol ω hω) (codeNoise_zero ω)
  have he (ω) (hT : (T:ℝ≥0∞)<(X ω).life) : EqOn (rp w ω) (v ω) (Icc 0 (T:ℝ)) := by
    intro r hr
    exact continuedRadialDriver_eq
      ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hT.le)
  -- a pole opposite to the starting point which avoids the marks
  obtain ⟨x,hx1,hx2,hxv⟩ := exists_rat_avoids_all
    (show a.w-π-π/8 < a.w-π+π/8 by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) a.v
  have hpole : |(x:ℝ)-(a.w-π)| < π/8 := abs_lt.2 ⟨by linarith,by linarith⟩
  have hAll (k : ℤ) (n : ℕ) : ∀ᵐ ω ∂P,ω∈G → (T:ℝ≥0∞)<(X ω).life →
      let p := wordWindowPrm x k n
      let y := (x:ℝ)-(X ω).W 0-2*π*k
      (∀ t∈Icc 0 (T:ℝ),Yp p.ε y (v ω) t∈Icc (4*p.ε) (2*π-4*p.ε)) →
      (∀ u ≤ T, diskGenerated (X ω).W u) ∧ DT T (radialTip (X ω).W) := by
    let p := wordWindowPrm x k n
    let y := (x:ℝ)-a.w-2*π*k
    have hε := wordWindowPrm_pos x k n
    have hε4 := wordWindowPrm_bound x k n
    have hεπ : p.ε<π := by linarith [hε4,Real.pi_pos]
    by_cases hy : y∈Icc (4*p.ε) (2*π-4*p.ε)
    · have hgap (i : a.Idx) : a.gap i≠y := by
        intro hh
        apply hxv i (k+a.turns i)
        simp only [CircleWord.gap,CircleWord.offset,y] at hh
        push_cast
        linarith
      have hXa : Adapted (usualAugmentation F P) (fun t ω => (X ω).past t) :=
        fun t => (hX.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
      have hcap : 0<T+1 := by positivity
      have hlocal := ae_chart_window_tips hTip hq4 hk
        (Ito.isFilteredBrownianReal_usualAugmentation hX.2.2.1)
        continuous_codeNoise codeNoise_zero hXa hXc hG hPG hsol p hε hε4 hy hgap hcap
      filter_upwards [hlocal] with ω hω
      dsimp only
      intro hωG hT hInside
      have hW0 : (X ω).W 0=a.w := (hinit ω hωG).1
      have hyw : y0 p w ω=y := by
        change (x:ℝ)-w 0 ω-2*π*k=y
        have hw0 : w 0 ω=(X ω).W 0 := continuedRadialDriver_eq zero_le
        rw [hw0,hW0]
      have hyv : (x:ℝ)-(X ω).W 0-2*π*k=y := by rw [hW0]
      have hInside' := hInside
      rw [hyv] at hInside'
      have hpar := chart_parameters_congr (A := 1) (y := y) (hw ω) (hv ω) hε hεπ T.2 (he ω hT)
      have hI : ∀ t∈Icc 0 (T:ℝ),Yp p.ε (y0 p w ω) (rp w ω) t∈Icc (4*p.ε) (2*π-4*p.ε) := by
        intro t ht
        rw [hyw,hpar.1 ht]
        exact hInside' t ht
      have hTc : (T:ℝ)<(T+1:ℝ≥0) := by push_cast;linarith
      obtain ⟨η,hη,hηc,hηm⟩ := hω T T.2 hTc (by simpa only [ENNReal.ofReal_coe_nnreal] using hT) hI
      rw [hyw] at hη hηc hηm
      change IsLoewnerTraceLT (chD 1 p.ε y (rp w ω) T) (up 1 p.ε y (rp w ω) T) η at hη
      change ContinuousOn η (Icc 0 (up 1 p.ε y (rp w ω) T)) at hηc
      change RT (up 1 p.ε y (rp w ω) T) η at hηm
      have hD : chD 1 p.ε y (rp w ω) T=chD 1 p.ε y (v ω) T :=
        chart_driver_congr (hw ω) (hv ω) hε hεπ one_pos T.2 (he ω hT)
      have hu : up 1 p.ε y (rp w ω) T=up 1 p.ε y (v ω) T := hpar.2.2.2.2 (right_mem_Icc.2 T.2)
      rw [hD,hu,← hyv] at hη
      rw [hu,← hyv] at hηc hηm
      exact tip_window (p := p) (hXc ω).1 hε hεπ hT0 hInside hη hηc hηm
    · exact ae_of_all _ fun ω hω _ => by
        dsimp only
        intro hin
        exfalso
        apply hy
        have h0 := hin 0 (left_mem_Icc.2 T.2)
        rw [WinDet.Yp_zero (hv ω) hε hεπ,(hinit ω hω).1] at h0
        exact h0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => hAll k n,hPG] with ω hh hω hT hcl
  have hW0 : (X ω).W 0=a.w := (hinit ω hω).1
  obtain ⟨k,n,hin⟩ := exists_window (hXc ω).1 (NNReal.coe_pos.2 hT0) hTπ (fun s hs =>
    hcl s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)) (pole := x) (by rw [hW0]; exact hpole)
  refine hh k n hω hT (fun t ht => ?_)
  have h4 : 4*(wordWindowPrm x k n).ε=1/((n:ℝ)+1) := by simp only [wordWindowPrm];ring
  rw [h4]
  exact hin t ht

/-- The Borel version. -/
def SoftT (T : ℝ≥0) (r : Radial) : Prop :=
  (T:ℝ≥0∞) < r.life → (∀ v : ℚ, |r.W (N35_4FinRes.clip T v)-r.W 0| ≤ π/16) → Cov T r.W

theorem measurable_softT (T : ℝ≥0) : Measurable (SoftT T) := by
  have hl : Measurable fun r : Radial => (T:ℝ≥0∞) < r.life :=
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const IGBlueprint.Lib.OneUnique.measurable_life)
  have hW := IGBlueprint.Lib.RadTransfer.measurable_W
  exact hl.imp (Measurable.imp (Measurable.forall fun v => measurableSet_setOfPred.1 (measurableSet_le
    (continuous_abs.measurable.comp ((hW _).sub (hW 0))) measurable_const)) (measurable_cov T))

theorem valid_window {T : ℝ≥0} {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hT : (T:ℝ≥0∞) < r.life) :
    ContinuousOn (radialTip r.W) (Icc 0 T) ∧ ∀ t ≤ T, N20_1T.tipM t r.W = radialTip r.W t := by
  have hsub : ∀ t ≤ T, (t:ℝ≥0∞) < r.life := fun t ht => (ENNReal.coe_le_coe.2 ht).trans_lt hT
  exact ⟨hv.1.mono fun t ht => hsub t ht.2, fun t ht => N20_1T.tipM_eq hc (hv.2 t (hsub t ht))⟩

theorem ae_softT (hTip : TipStep.{0}) {q μ : ℝ} (hq4 : 4 < q) {a : CircleWord} (ha : a.ordered) {T : ℝ≥0} (hT0 : 0 < T)
    (hTπ : (T:ℝ) ≤ π/16) : ∀ᵐ r ∂radial q μ a, SoftT T r := by
  have hq : 0 < q := by linarith
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr
    intro h
    rw [hr.2.2 hk] at h
    exact absurd h not_lt_zero
  filter_upwards [ae_start_tips (μ := μ) hTip hq4 ha hT0 hTπ,ae_radial_live_cuts (μ := μ) hq ha hk,
    ae_radial_valid_all (μ := μ) hq ha] with r h1 h2 h3 hT hcl
  obtain ⟨h4,h5⟩ := valid_window h2.1.1 h3.1 hT
  have hosc := N35_4FinRes.all_of_rat (E := Iic (π/16)) isClosed_Iic (f := fun t => |r.W t-r.W 0|)
    ((h2.1.1.sub continuous_const).abs.continuousOn) hcl
  exact cov_of_dt h4 h5 (h1 hT fun v hv' => (show |r.W v-r.W 0| ≤ π/16 from hosc v hv').trans_lt
    (by linarith [Real.pi_pos])).2

/-- **The tips after a fixed time.** -/
theorem ae_rest_tips (hTip : TipStep.{0}) {q μ : ℝ} (hq4 : 4 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed)
    (s : ℝ≥0) {T : ℝ≥0} (hT0 : 0 < T) (hTπ : (T:ℝ) ≤ π/16) :
    ∀ᵐ r ∂radial q μ a, (s:ℝ≥0∞) < r.life → (r.rest s).valid ∧ SoftT T (r.rest s) := by
  have hq : 0 < q := by linarith
  have hτ : RecordStop (radial q μ a) Radial.past (fun _ => s) :=
    ⟨aemeasurable_const,fun u => ⟨{r | s≤u},MeasurableSet.const _,ae_of_all _ fun _ => Iff.rfl⟩⟩
  filter_upwards [ae_radial_live_cuts (μ := μ) hq ha hk,
    ae_imp_of_ae_restrict (ae_event_at_recordStop (μ := μ) hq ha hk hτ
      (measurable_radialValidityEvent _) fun b hb => ae_radialValidityEvent hq hb),
    ae_imp_of_ae_restrict (ae_event_at_recordStop (p := fun _ => SoftT T) (μ := μ) hq ha hk hτ
      (measurable_softT T) fun b hb => ae_softT hTip hq4 hb hT0 hTπ)] with r hr hval hsoft hs
  exact ⟨radialValidityEvent_valid ⟨hr.1.1.comp (continuous_const.add continuous_id),
    fun i => (hr.1.2 i).comp (continuous_const.add continuous_id)⟩ (hval hs),hsoft hs⟩

end IGBlueprint.Lib.N71_2Fin
