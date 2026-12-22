import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6Stop
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N37_3Opening

/-!
The field of a ready word restarted at the cut time of the two seeds, for node 8.2.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Supp12.DS3Reach InteractingSLE.Exist.Param12
open InteractingSLE.Sec5.Markov InteractingSLE.Sec7 InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6RestartGen
open IGBlueprint.Lib.N4_6RestartActual

private theorem inter_eq_setLIntegral_condExp {Ω X Z : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] (hm : m ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet[m] E) {C : Ω → X} (hC : Measurable[m] C)
    {Y : Ω → Z} (hY : Measurable Y) {G : Set (X × Z)} (hG : MeasurableSet G) :
    P (E ∩ {ω | (C ω, Y ω) ∈ G}) = ∫⁻ ω in E, condExpKernel P m ω {ω' | (C ω, Y ω') ∈ G} ∂P := by
  have hfst : @Measurable (Ω × Ω) Ω (m.prod mΩ) m Prod.fst := @measurable_fst Ω Ω m mΩ
  set s : Set (Ω × Ω) := {p | p.1 ∈ E ∧ (C p.1, Y p.2) ∈ G} with hs
  have hsm : MeasurableSet[m.prod mΩ] s :=
    (hfst hE).inter
      (((hC.comp hfst).prodMk (hY.comp (@measurable_snd Ω Ω m mΩ))) hG)
  have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have h := congrArg (fun μ : @Measure (Ω × Ω) (m.prod mΩ) => μ s)
    (compProd_trim_condExpKernel (μ := P) hm)
  rw [Measure.map_apply hdiag hsm, Measure.compProd_apply hsm] at h
  have hf : Measurable[m] fun ω => condExpKernel P m ω (Prod.mk ω ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left hsm
  rw [lintegral_trim hm hf] at h
  have e : (fun ω => condExpKernel P m ω (Prod.mk ω ⁻¹' s)) =
      E.indicator fun ω => condExpKernel P m ω {ω' | (C ω, Y ω') ∈ G} := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]; congr 1; ext ω'; simp [hs, hω]
    · rw [indicator_of_notMem hω]
      have : Prod.mk ω ⁻¹' s = ∅ := by ext ω'; simp [hs, hω]
      rw [this, measure_empty]
  rw [e, lintegral_indicator (hm _ hE)] at h
  exact h.symm

theorem measurable_stateWord {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) :
    Measurable (stateWord ρL ρR) := by
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable fun x : St nL nR => fun i => (x.2.1 i, ρL i) :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const
  have h2 : Measurable fun x : St nL nR => fun j => (x.2.2 j, ρR j) :=
    measurable_pi_iff.2 fun j =>
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).prodMk measurable_const
  exact (N42_1ListCode.measurable_ofFn.comp h1).prodMk (N42_1ListCode.measurable_ofFn.comp h2)

private theorem ordered_mkWord' {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} (h : IsOrderedForceWord xL xR) : (mkWord ρL ρR xL xR).ordered := by
  set w := mkWord ρL ρR xL xR with hwdef
  have hmL : w.left.length = nL := by simp [hwdef, mkWord]
  have hmR : w.right.length = nR := by simp [hwdef, mkWord]
  have eL : ∀ i, w.xL i = xL (Fin.cast hmL i) := fun i => by simp [hwdef, mkWord, Word.xL] <;> rfl
  have eR : ∀ j, w.xR j = xR (Fin.cast hmR j) := fun j => by simp [hwdef, mkWord, Word.xR] <;> rfl
  unfold Word.ordered
  refine ⟨fun a b hab => ?_, fun i => ?_, fun a b hab => ?_, fun j => ?_⟩
  · rw [eL a, eL b]; exact h.1 (show Fin.cast hmL a ≤ Fin.cast hmL b from hab)
  · rw [eL]; exact h.2.1 _
  · rw [eR a, eR b]; exact h.2.2.1 (show Fin.cast hmR a ≤ Fin.cast hmR b from hab)
  · rw [eR]; exact h.2.2.2 _

/-- A measurable time and state of a generated stage give a measurable restarted
state and active code. -/
private theorem measurable_genPair (k : ℝ) {E : Type*} [MeasurableSpace E]
    (T : Stage → ℝ≥0) (S : Stage → E) (hT : Measurable fun a : N4_6Gen.Gen => T a.1)
    (hS : Measurable fun a : N4_6Gen.Gen => S a.1) :
    Measurable fun p : {p : Stage × HField | p.1 ∈ N4_6Gen.Gen} =>
      (S p.1.1, N62_4.activeCode k p.1.1 p.1.2 (T p.1.1)) := by
  have hg : Measurable fun p : {p : Stage × HField | p.1 ∈ N4_6Gen.Gen} =>
      (⟨p.1.1, p.2⟩ : N4_6Gen.Gen) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  refine (hS.comp hg).prodMk ?_
  exact Measurable.comp
    (g := fun x : (Stage × ℝ≥0) × HField => N62_4.activeCode k x.1.1 x.2 x.1.2)
    (f := fun p : {p : Stage × HField | p.1 ∈ N4_6Gen.Gen} => ((p.1.1, T p.1.1), p.1.2))
    (N62_4.measurable_activeCode k)
    (((measurable_fst.comp measurable_subtype_coe).prodMk (hT.comp hg)).prodMk
      (measurable_snd.comp measurable_subtype_coe))

/-- The word state read off a stopped driving history. -/
noncomputable def histState {nL nR : ℕ} (y : DrivingHist nL nR) : St nL nR :=
  ((valueAt y (histTime y)).1, fun i => (valueAt y (histTime y)).2.1 i - (valueAt y (histTime y)).1,
    fun j => (valueAt y (histTime y)).2.2 j - (valueAt y (histTime y)).1)

theorem measurable_histState {nL nR : ℕ} : Measurable (histState (nL := nL) (nR := nR)) := by
  have hv : Measurable fun y : DrivingHist nL nR => valueAt y (histTime y) := by
    have h0 := (measurable_valueAt (nL := nL) (nR := nR)).comp
      (measurable_id.prodMk (measurable_histTime (nL := nL) (nR := nR)))
    exact h0
  refine hv.fst.prodMk ((measurable_pi_iff.2 fun i => ?_).prodMk (measurable_pi_iff.2 fun j => ?_))
  · exact ((measurable_pi_apply i).comp hv.snd.fst).sub hv.fst
  · exact ((measurable_pi_apply j).comp hv.snd.snd).sub hv.fst

theorem histState_stopped {nL nR : ℕ} {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : Ω → ℝ≥0} {ω : Ω}
    {y : DrivingHist nL nR} (hωE : (T ω : ℝ≥0∞) < ζ ω)
    (hKω : y = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) :
    histState y = (W (T ω) ω, fun i => VL i (T ω) ω - W (T ω) ω,
      fun j => VR j (T ω) ω - W (T ω) ω) := by
  have hval : valueAt y (histTime y) = (W (T ω) ω, fun i => VL i (T ω) ω,
      fun j => VR j (T ω) ω) := by
    have ht : histTime y = T ω := by
      rw [hKω]; rfl
    rw [ht]
    refine valueAt_eq_of_tendsto (tendsto_const_nhds.congr fun n => ?_)
    rw [hKω]
    show _ = completedState W VL VR ζ
      (stopAt (fun ω => (T ω : WithTop ℝ≥0)) (upDyad n (T ω)) ω) ω
    rw [stopAt_of_eq_coe (τ := fun ω => (T ω : WithTop ℝ≥0)) (ω := ω) (s := T ω) rfl,
      min_eq_right (le_upDyad n (T ω))]
    unfold completedState
    rw [if_pos hωE]
    rfl
  simp only [histState, hval]

set_option maxHeartbeats 2000000 in
/-- The cut time is a stopping time, positive, and strictly before the life exactly on the cut
event. -/
theorem cut_stopping {k : ℝ} (hk0 : 0 < k) {w : Word} (hw : w.ready)
    (hnL : 0 < w.left.length) (hnR : 0 < w.right.length) {r : ℝ}
    (hr : w.xR ⟨0, hnR⟩ - w.xL ⟨0, hnL⟩ < r) (hr4 : r ≤ 4)
    {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) :
    IsStoppingTime (drivingFiltration P hX)
        (fun ω => (cutTime hnL hnR r (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, 0 < cutTime hnL hnR r (stageOfC w W VL VR ζ ω) ∧
        (stageOfC w W VL VR ζ ω ∈ cutOK hnL hnR r ↔
          (cutTime hnL hnR r (stageOfC w W VL VR ζ ω) : ℝ≥0∞) < ζ ω) := by
  classical
  have hwo : w.ordered := hw.1
  have hr0 : 0 ≤ r := by
    have h1 := hwo.2.1 ⟨0, hnL⟩
    have h2 := hwo.2.2.2 ⟨0, hnR⟩
    linarith
  let A := stageOfC w W VL VR ζ
  have hAm : Measurable A := N4_6.measurable_stageOfC hC
  let VL' (i : Fin w.left.length) (t : ℝ≥0) (ω : Ω) := (A ω).V .left i t
  let VR' (j : Fin w.right.length) (t : ℝ≥0) (ω : Ω) := (A ω).V .right j t
  have hgood := ae_good_stageOfC hk0 hC
  have hζm : Measurable ζ :=
    N2_3.measurable_drive_life.comp (N2_3.measurable_toDrive.comp hAm)
  have hADeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      (A ω).W t = W t ω ∧ (∀ i, VL' i t ω = VL i t ω) ∧ (∀ j, VR' j t ω = VR j t ω) := by
    filter_upwards [hgood] with ω hg t ht
    obtain ⟨h1, h2, h3⟩ := hg.2.2 t ht
    exact ⟨h1, fun i => h2 i, fun j => h3 j⟩
  -- adaptedness of the stage's marks
  have hmod : ∀ (Z Z' : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (Z' t)) →
      AdaptedBefore (drivingFiltration P hX) ζ Z →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → Z' t ω = Z t ω) →
      AdaptedBefore (drivingFiltration P hX) ζ Z' := by
    intro Z Z' hZ' hZ heq t S hS
    set s : Set Ω := {ω | ↑t < ζ ω ∧ Z t ω ∈ S}
    set s' : Set Ω := {ω | ↑t < ζ ω ∧ Z' t ω ∈ S}
    have hs : MeasurableSet[drivingFiltration P hX t] s := hZ t S hS
    have hsm : MeasurableSet s := (drivingFiltration P hX).le t _ hs
    have hs'm : MeasurableSet s' := (measurableSet_lt measurable_const hζm).inter (hZ' t hS)
    have hae : ∀ᵐ ω ∂P, (ω ∈ s' ↔ ω ∈ s) := by
      filter_upwards [heq] with ω hω
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hω t h1] at h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hω t h1]⟩
    have h1 : P (s' \ s) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hae] with ω hω hc
      exact hc.2 (hω.1 hc.1)
    have h2 : P (s \ s') = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hae] with ω hω hc
      exact hc.2 (hω.2 hc.1)
    have d1 : MeasurableSet[drivingFiltration P hX t] (s' \ s) :=
      InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (hs'm.diff hsm) h1 t
    have d2 : MeasurableSet[drivingFiltration P hX t] (s \ s') :=
      InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (hsm.diff hs'm) h2 t
    have e : s' = (s \ (s \ s')) ∪ (s' \ s) := by
      ext ω
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    change MeasurableSet[drivingFiltration P hX t] s'
    rw [e]
    exact (hs.diff d2).union d1
  have hVLm : ∀ i t, Measurable (VL' i t) := fun i t =>
    (N2_3.measurable_drive_V_at .left i t).comp (N2_3.measurable_toDrive.comp hAm)
  have hVRm : ∀ j t, Measurable (VR' j t) := fun j t =>
    (N2_3.measurable_drive_V_at .right j t).comp (N2_3.measurable_toDrive.comp hAm)
  have haug : killedDrivingFiltration hX ≤ drivingFiltration P hX :=
    InteractingSLE.Ito.le_usualAugmentation _ _
  have hVLad : ∀ i, AdaptedBefore (drivingFiltration P hX) ζ (VL' i) := fun i =>
    hmod (VL i) (VL' i) (hVLm i)
      (fun t S hS => haug t _ (InteractingSLE.Coupling.adaptedBefore_killedDriving_VL hX i t S hS))
      (by filter_upwards [hADeq] with ω hω t ht using (hω t ht).2.1 i)
  have hVRad : ∀ j, AdaptedBefore (drivingFiltration P hX) ζ (VR' j) := fun j =>
    hmod (VR j) (VR' j) (hVRm j)
      (fun t S hS => haug t _ (InteractingSLE.Coupling.adaptedBefore_killedDriving_VR hX j t S hS))
      (by filter_upwards [hADeq] with ω hω t ht using (hω t ht).2.2 j)
  let T : Ω → ℝ≥0 := fun ω => cutTime hnL hnR r (A ω)
  have hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) := by
    haveI : (drivingFiltration P hX).IsRightContinuous := by
      unfold drivingFiltration; infer_instance
    have h1 := isStoppingTime_TR hnL hnR (𝓖 := drivingFiltration P hX) (ζ := ζ) (r := r)
      (VL := VL') (VR := VR') hVLad hVRad
      (fun i ω => ((StageLaw.continuous_driveOf (w := w) (W := W) (VL := VL) (VR := VR) (ζ := ζ) ω).2
        .left i).continuousOn)
      (fun j ω => ((StageLaw.continuous_driveOf (w := w) (W := W) (VL := VL) (VR := VR) (ζ := ζ) ω).2
        .right j).continuousOn)
    exact h1
  -- the cut happens before time one, at a positive time
  have hcut : ∀ᵐ ω ∂P, 0 < T ω ∧ (A ω ∈ cutOK hnL hnR r ↔ (T ω : ℝ≥0∞) < ζ ω) := by
    filter_upwards [hC.1.2.2.2.2, hADeq] with ω hp heq
    have hF := hp.isForcePath
    have hkill : ∀ (u : Unit) (t : ℝ≥0),
        killedFam ζ (Supp12.DS3Reach.gapR hnL hnR r VL' VR') u t ω = killedFam ζ (Supp12.DS3Reach.gapR hnL hnR r VL VR) u t ω := by
      intro u t
      simp only [killedFam, Girsanov.killed, Supp12.DS3Reach.gapR]
      split_ifs with ht
      · rw [(heq t ht).2.1 ⟨0, hnL⟩, (heq t ht).2.2 ⟨0, hnR⟩]
      · rfl
    have htau : tauR hnL hnR r ζ VL' VR' ω = tauR hnL hnR r ζ VL VR ω := by
      unfold tauR InteractingSLE.Sec2.Assembly2.hitTime
      simp only [hkill]
    have hle := tauR_le hnL hnR (W := W) (VL := VL) (VR := VR) (ζ := ζ) (ω := ω) (r := r) hF hr0
    have h1 : tauR hnL hnR r ζ VL' VR' ω ≤ 1 := by
      rw [htau]
      refine hle.trans ?_
      exact_mod_cast Real.toNNReal_le_one.2 (by nlinarith)
    have hne : tauR hnL hnR r ζ VL' VR' ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
    have hTeq : (T ω : ℝ≥0∞) = tauR hnL hnR r ζ VL' VR' ω := by
      show ((min (tauR hnL hnR r ζ VL' VR' ω) 1).toNNReal : ℝ≥0∞) = _
      rw [min_eq_left h1, ENNReal.coe_toNNReal hne]
    have hiff : A ω ∈ cutOK hnL hnR r ↔ (T ω : ℝ≥0∞) < ζ ω := by
      show tauR hnL hnR r ζ VL' VR' ω < ζ ω ↔ (T ω : ℝ≥0∞) < ζ ω
      rw [hTeq]
    refine ⟨?_, hiff⟩
    by_contra h0
    have h0' : T ω = 0 := le_antisymm (not_lt.1 h0) bot_le
    have htau0 : tauR hnL hnR r ζ VL VR ω = 0 := by
      rw [← htau, ← hTeq, h0', ENNReal.coe_zero]
    have hζ0 : tauR hnL hnR r ζ VL VR ω < ζ ω := by
      rw [htau0]; exact pos_iff_ne_zero.2 (fun h => hw.2 (hF.threshold_of_eq_zero h))
    have h2 := le_crossGap_tauR hnL hnR (W := W) (VL := VL) (VR := VR) (ζ := ζ) (ω := ω) (r := r) hF hζ0
    rw [htau0, ENNReal.toNNReal_zero] at h2
    simp only [cg] at h2
    have h3 := hF.vR_zero ⟨0, hnR⟩
    have h4 := hF.vL_zero ⟨0, hnL⟩
    change r ≤ VR ⟨0, hnR⟩ 0 ω - VL ⟨0, hnL⟩ 0 ω at h2
    rw [h3, h4] at h2
    linarith
  exact ⟨hT, hcut⟩

set_option maxHeartbeats 2000000 in
/-- The cut-field identity, with the marks indexed by the lengths of the word. -/
private theorem cut_field_word {k : ℝ} (hk : ordinary k) (w : Word) (hw : w.ready)
    (hnL : 0 < w.left.length) (hnR : 0 < w.right.length) {r : ℝ}
    (hr : w.xR ⟨0, hnR⟩ - w.xL ⟨0, hnL⟩ < r) (hr4 : r ≤ 4)
    (G : Set (St w.left.length w.right.length × HField)) (hG : MeasurableSet G) :
    (w.field k) {h | sampleStage (k, w, h) ∈ cutOK hnL hnR r ∧
        (cutState hnL hnR r (sampleStage (k, w, h)),
          N62_4.activeCode k (sampleStage (k, w, h)) h
            (cutTime hnL hnR r (sampleStage (k, w, h)))) ∈ G} =
      ∫⁻ a in cutOK hnL hnR r, ((stateWord w.ρL w.ρR (cutState hnL hnR r a)).field k)
        {h' | (cutState hnL hnR r a, h') ∈ G} ∂(stageLaw k w) := by
  classical
  have hk0 : 0 < k := hk.1
  have hwo : w.ordered := hw.1
  have hr0 : 0 ≤ r := by
    have h1 := hwo.2.1 ⟨0, hnL⟩
    have h2 := hwo.2.2.2 ⟨0, hnR⟩
    linarith
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk0 hwo
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let A := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk0 hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hAm : Measurable A := N4_6.measurable_stageOfC hC
  have hhm : Measurable h := measurable_snd
  -- the coupled law and the stage law on this space
  have hcpl : coupled k w = P.map (fun ω => (A ω, h ω)) := by
    have h1 := isCoupledLaw_of_coupling hk0 hwo hC
    exact N2_3.isCoupledLaw_unique hk0 hwo (Classical.epsilon_spec ⟨_, h1⟩) h1
  have hstage : stageLaw k w = P.map A := by
    rw [← N15_6.coupled_fst hk0 hwo, hcpl, Measure.map_map measurable_fst (hAm.prodMk hhm)]
    rfl
  -- the paths of the stage
  let VL' (i : Fin w.left.length) (t : ℝ≥0) (ω : Ω) := (A ω).V .left i t
  let VR' (j : Fin w.right.length) (t : ℝ≥0) (ω : Ω) := (A ω).V .right j t
  have hgood := ae_good_stageOfC hk0 hC
  have hζm : Measurable ζ :=
    N2_3.measurable_drive_life.comp (N2_3.measurable_toDrive.comp hAm)
  have hADeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      (A ω).W t = W t ω ∧ (∀ i, VL' i t ω = VL i t ω) ∧ (∀ j, VR' j t ω = VR j t ω) := by
    filter_upwards [hgood] with ω hg t ht
    obtain ⟨h1, h2, h3⟩ := hg.2.2 t ht
    exact ⟨h1, fun i => h2 i, fun j => h3 j⟩
  obtain ⟨hT0, hcut0⟩ := cut_stopping hk0 hw hnL hnR hr hr4 hC hX
  let T : Ω → ℝ≥0 := fun ω => cutTime hnL hnR r (A ω)
  have hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) := hT0
  have hcut : ∀ᵐ ω ∂P, 0 < T ω ∧ (A ω ∈ cutOK hnL hnR r ↔ (T ω : ℝ≥0∞) < ζ ω) := hcut0
  let E : Set Ω := {ω | (T ω : ℝ≥0∞) < ζ ω}
  have hE : MeasurableSet[hT.measurableSpace] E := measurableSet_lt_life hX hT
  obtain ⟨K, hKm, R, hR⟩ := restart_identified_with_history hk0 hwo hC hX T hT
  let Φ : DrivingHist w.left.length w.right.length → St w.left.length w.right.length := histState
  have hΦ : Measurable Φ := measurable_histState
  let Cm : Ω → St w.left.length w.right.length := fun ω => Φ (K ω)
  have hCm : Measurable[hT.measurableSpace] Cm := hΦ.comp hKm
  have hfacts : ∀ᵐ ω ∂P, ω ∈ E →
      Cm ω = cutState hnL hnR r (A ω) ∧
      (Cm ω = (W (T ω) ω, fun i => VL i (T ω) ω - W (T ω) ω, fun j => VR j (T ω) ω - W (T ω) ω)) ∧
      ω ∈ R.F ∧ R.u ω = stateWord w.ρL w.ρR (Cm ω) ∧
      N62_4.activeCode k (A ω) (h ω) (T ω) = (R.Y ω).2 := by
    filter_upwards [hR, hcut, hADeq, N4_6LandingStop.ae_stageOfC_gen hk0 hwo hC] with ω hRω hc heq hgen hωE
    obtain ⟨hKω, -, -, -, -, -, hF, hu, hY⟩ := hRω hc.1 hωE
    have hC2 : Cm ω = (W (T ω) ω, fun i => VL i (T ω) ω - W (T ω) ω,
        fun j => VR j (T ω) ω - W (T ω) ω) := histState_stopped hωE hKω
    have hq := heq (T ω) hωE
    have hC1 : Cm ω = cutState hnL hnR r (A ω) := by
      rw [hC2]
      show _ = ((A ω).W (T ω), fun i => VL' i (T ω) ω - (A ω).W (T ω),
        fun j => VR' j (T ω) ω - (A ω).W (T ω))
      simp only [hq.1, hq.2.1, hq.2.2]
    have hg := N4_6Gen.generated_of_mem hgen
    refine ⟨hC1, hC2, hF, ?_, ?_⟩
    · rw [hu, hC1]; rfl
    · rw [hY]
      exact N62_4.activeCode_eq hgen.1.1.1 hgen.1.2.1
  -- the integrand
  let Ψ : St w.left.length w.right.length → ℝ≥0∞ := fun x =>
    (stateWord w.ρL w.ρR x).field k {h' | (x, h') ∈ G}
  have hΨ : Measurable Ψ := by
    let κ : Kernel (St w.left.length w.right.length) HField :=
      ⟨fun x => (stateWord w.ρL w.ρR x).field k,
        (N7_3Base.measurable_word_field k hk0).comp (measurable_stateWord w.ρL w.ρR)⟩
    haveI : IsMarkovKernel κ := ⟨fun x => N7_3Base.isProbabilityMeasure_word_field hk0 _⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) hG
  -- measurable versions on the set of generated stages
  let cs : Stage → St w.left.length w.right.length := fun a =>
    if h : a ∈ N4_6Gen.Gen then cutState hnL hnR r a else 0
  have hcs : Measurable cs :=
    Measurable.dite (s := N4_6Gen.Gen) (measurable_cutState_gen hnL hnR r) measurable_const
      N4_6Gen.measurableSet_gen
  let F : Stage × HField → St w.left.length w.right.length × HField := fun p =>
    if h : p.1 ∈ N4_6Gen.Gen then
      (cutState hnL hnR r p.1, N62_4.activeCode k p.1 p.2 (cutTime hnL hnR r p.1)) else (0, p.2)
  have hF : Measurable F := by
    exact Measurable.dite (s := {p : Stage × HField | p.1 ∈ N4_6Gen.Gen})
      (f := fun p => (cutState hnL hnR r p.1.1,
        N62_4.activeCode k p.1.1 p.1.2 (cutTime hnL hnR r p.1.1)))
      (g := fun p => (0, p.1.2)) ((measurable_genPair k (cutTime hnL hnR r) (cutState hnL hnR r)
      (measurable_cutTime_gen hnL hnR r) (measurable_cutState_gen hnL hnR r)))
      (measurable_const.prodMk measurable_subtype_coe.snd)
      (measurable_fst N4_6Gen.measurableSet_gen)
  set S : Set (Stage × HField) := {p | p.1 ∈ cutOK hnL hnR r ∧
    (cutState hnL hnR r p.1, N62_4.activeCode k p.1 p.2 (cutTime hnL hnR r p.1)) ∈ G} with hSdef
  have hSn : NullMeasurableSet S (coupled k w) := by
    have h0 : MeasurableSet (Prod.fst ⁻¹' (N4_6Gen.Gen ∩ cutOK hnL hnR r) ∩ F ⁻¹' G) :=
      (measurable_fst (measurableSet_gen_cutOK hnL hnR r)).inter (hF hG)
    refine h0.nullMeasurableSet.congr ?_
    have hgen : ∀ᵐ p ∂coupled k w, p.1 ∈ N4_6Gen.Gen := by
      have h1 := ae_gen_stageLaw hk0 hwo
      rw [← N15_6.coupled_fst hk0 hwo] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    filter_upwards [hgen] with p hp
    apply propext
    show (p.1 ∈ N4_6Gen.Gen ∧ p.1 ∈ cutOK hnL hnR r) ∧ F p ∈ G ↔ p ∈ S
    have e : F p = (cutState hnL hnR r p.1,
        N62_4.activeCode k p.1 p.2 (cutTime hnL hnR r p.1)) := dif_pos hp
    rw [e]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hp, h.1⟩, h.2⟩⟩
  -- the left side
  have hsample : (w.field k).map (fun h : HField => (sampleStage (k, w, h), h)) = coupled k w :=
    N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hw
  have hfm : AEMeasurable (fun h : HField => (sampleStage (k, w, h), h)) (w.field k) :=
    ((N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      ).prodMk measurable_id).aemeasurable
  have hL : (w.field k) {h | sampleStage (k, w, h) ∈ cutOK hnL hnR r ∧
        (cutState hnL hnR r (sampleStage (k, w, h)),
          N62_4.activeCode k (sampleStage (k, w, h)) h
            (cutTime hnL hnR r (sampleStage (k, w, h)))) ∈ G} =
      P ((fun ω => (A ω, h ω)) ⁻¹' S) := by
    have h1 : (w.field k) ((fun h : HField => (sampleStage (k, w, h), h)) ⁻¹' S) =
        coupled k w S := by
      rw [← hsample] at hSn ⊢
      exact (Measure.map_apply₀ hfm hSn).symm
    refine Eq.trans h1 ?_
    rw [hcpl] at hSn ⊢
    exact Measure.map_apply₀ (hAm.prodMk hhm).aemeasurable hSn
  have hYm : Measurable fun ω => (R.Y ω).2 := R.mY.snd
  have hset : ((fun ω => (A ω, h ω)) ⁻¹' S : Set Ω) =ᵐ[P]
      (E ∩ {ω | (Cm ω, (R.Y ω).2) ∈ G} : Set Ω) := by
    filter_upwards [hcut, hfacts] with ω hc hf
    apply propext
    show A ω ∈ cutOK hnL hnR r ∧ (cutState hnL hnR r (A ω),
      N62_4.activeCode k (A ω) (h ω) (T ω)) ∈ G ↔ ω ∈ E ∧ (Cm ω, (R.Y ω).2) ∈ G
    constructor
    · rintro ⟨h1, h2⟩
      have hωE := hc.2.1 h1
      obtain ⟨e1, -, -, -, e4⟩ := hf hωE
      exact ⟨hωE, by rw [e1, ← e4]; exact h2⟩
    · rintro ⟨hωE, h2⟩
      obtain ⟨e1, -, -, -, e4⟩ := hf hωE
      exact ⟨hc.2.2 hωE, by rw [← e1, e4]; exact h2⟩
  have hkern : ∀ᵐ ω ∂P, ω ∈ E →
      condExpKernel P hT.measurableSpace ω {ω' | (Cm ω, (R.Y ω').2) ∈ G} = Ψ (Cm ω) := by
    filter_upwards [hfacts, R.law, hC.1.2.2.2.2] with ω hf hlaw hp hωE
    obtain ⟨-, e2, hFω, hu, -⟩ := hf hωE
    have hord : (R.u ω).ordered := by
      rw [hu, e2]
      have ht : (T ω : ℝ≥0∞) < ζ ω := hωE
      have hp' := hp
      obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -⟩ := hp'
      refine ordered_mkWord' _ _ ⟨fun i j hij => sub_le_sub_right (hanti _ ht hij) _,
        fun i => sub_nonpos.2 (hLw _ ht i), fun i j hij => sub_le_sub_right (hmono _ ht hij) _,
        fun i => sub_nonneg.2 (hwR _ ht i)⟩
    have hmap := hlaw hFω hord
    have h2 : (condExpKernel P hT.measurableSpace ω).map (fun ω' => (R.Y ω').2) = (R.u ω).field k := by
      rw [← N37_3.paired_snd hk0 hord, ← hmap, Measure.map_map measurable_snd R.mY]
      rfl
    show _ = (stateWord w.ρL w.ρR (Cm ω)).field k (Prod.mk (Cm ω) ⁻¹' G)
    rw [← hu, ← h2, Measure.map_apply hYm (measurable_prodMk_left hG)]
    rfl
  have hR' : (∫⁻ a in cutOK hnL hnR r, Ψ (cutState hnL hnR r a) ∂(stageLaw k w)) =
      ∫⁻ ω in E, Ψ (Cm ω) ∂P := by
    have h1 : (∫⁻ a in cutOK hnL hnR r, Ψ (cutState hnL hnR r a) ∂(stageLaw k w)) =
        ∫⁻ a in N4_6Gen.Gen ∩ cutOK hnL hnR r, Ψ (cs a) ∂(stageLaw k w) := by
      have e : (cutOK hnL hnR r : Set Stage) =ᵐ[stageLaw k w]
          (N4_6Gen.Gen ∩ cutOK hnL hnR r : Set Stage) := by
        filter_upwards [ae_gen_stageLaw hk0 hwo] with a ha
        exact propext ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
      rw [setLIntegral_congr e]
      refine setLIntegral_congr_fun (measurableSet_gen_cutOK hnL hnR r) (fun a ha => ?_)
      simp only [cs, dif_pos ha.1]
    have h2 : (∫⁻ a in N4_6Gen.Gen ∩ cutOK hnL hnR r, Ψ (cs a) ∂(stageLaw k w)) =
        ∫⁻ ω in A ⁻¹' (N4_6Gen.Gen ∩ cutOK hnL hnR r), Ψ (cs (A ω)) ∂P := by
      rw [hstage]
      exact setLIntegral_map (measurableSet_gen_cutOK hnL hnR r) (hΨ.comp hcs) hAm
    have hgenA : ∀ᵐ ω ∂P, A ω ∈ N4_6Gen.Gen := by
      have h3 := ae_gen_stageLaw hk0 hwo
      rw [hstage] at h3
      exact ae_of_ae_map hAm.aemeasurable h3
    have e2 : (A ⁻¹' (N4_6Gen.Gen ∩ cutOK hnL hnR r) : Set Ω) =ᵐ[P] E := by
      filter_upwards [hgenA, hcut] with ω hg hc
      exact propext ⟨fun h => hc.2.1 h.2, fun h => ⟨hg, hc.2.2 h⟩⟩
    rw [h1, h2, setLIntegral_congr e2]
    refine lintegral_congr_ae ((ae_restrict_iff' (m0 := _) (hT.measurableSpace_le _ hE)).2 ?_)
    filter_upwards [hgenA, hfacts] with ω hg hf hωE
    rw [(hf hωE).1]
    exact congrArg Ψ (dif_pos hg)
  refine hL.trans (Eq.trans ?_ hR'.symm)
  rw [measure_congr hset,
    inter_eq_setLIntegral_condExp hT.measurableSpace_le P hE hCm hYm hG]
  exact setLIntegral_congr_fun_ae (hT.measurableSpace_le _ hE) hkern

/-- **The field of a ready word, restarted at the cut time of the two seeds.** -/
theorem cut_field {k : ℝ} (hk : ordinary k) {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {ρL xL : Fin nL → ℝ} {ρR xR : Fin nR → ℝ} {r : ℝ} (hw : (mkWord ρL ρR xL xR).ready)
    (hr : xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r) (hr4 : r ≤ 4)
    (G : Set (St nL nR × HField)) (hG : MeasurableSet G) :
    ((mkWord ρL ρR xL xR).field k) {h | sampleStage (k, mkWord ρL ρR xL xR, h) ∈ cutOK hnL hnR r ∧
        (cutState hnL hnR r (sampleStage (k, mkWord ρL ρR xL xR, h)),
          N62_4.activeCode k (sampleStage (k, mkWord ρL ρR xL xR, h)) h
            (cutTime hnL hnR r (sampleStage (k, mkWord ρL ρR xL xR, h)))) ∈ G} =
      ∫⁻ a in cutOK hnL hnR r, ((stateWord ρL ρR (cutState hnL hnR r a)).field k)
        {h' | (cutState hnL hnR r a, h') ∈ G} ∂(stageLaw k (mkWord ρL ρR xL xR)) := by
  have key : ∀ (w : Word) {nL nR : ℕ} (_ : w.left.length = nL) (_ : w.right.length = nR)
      (hnL : 0 < nL) (hnR : 0 < nR) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
      (_ : w.ready) (_ : ∀ (i : Fin w.left.length) (j : Fin w.right.length),
        i.val = 0 → j.val = 0 → w.xR j - w.xL i < r)
      (_ : ∀ i, w.ρL i = ρL (Fin.cast (by assumption) i))
      (_ : ∀ j, w.ρR j = ρR (Fin.cast (by assumption) j))
      (G : Set (St nL nR × HField)) (_ : MeasurableSet G),
      (w.field k) {h | sampleStage (k, w, h) ∈ cutOK hnL hnR r ∧
          (cutState hnL hnR r (sampleStage (k, w, h)),
            N62_4.activeCode k (sampleStage (k, w, h)) h
              (cutTime hnL hnR r (sampleStage (k, w, h)))) ∈ G} =
        ∫⁻ a in cutOK hnL hnR r, ((stateWord ρL ρR (cutState hnL hnR r a)).field k)
          {h' | (cutState hnL hnR r a, h') ∈ G} ∂(stageLaw k w) := by
    intro w nL nR eL eR hnL hnR ρL ρR hw hr hρL hρR G hG
    subst eL eR
    obtain rfl : w.ρL = ρL := funext fun i => by simpa using hρL i
    obtain rfl : w.ρR = ρR := funext fun j => by simpa using hρR j
    exact cut_field_word hk w hw hnL hnR (hr _ _ rfl rfl) hr4 G hG
  have eL : (mkWord ρL ρR xL xR).left.length = nL := by simp [mkWord]
  have eR : (mkWord ρL ρR xL xR).right.length = nR := by simp [mkWord]
  have hgL : ∀ i, (mkWord ρL ρR xL xR).left.get i = (xL (Fin.cast eL i), ρL (Fin.cast eL i)) :=
    fun i => List.get_ofFn _ i
  have hgR : ∀ j, (mkWord ρL ρR xL xR).right.get j = (xR (Fin.cast eR j), ρR (Fin.cast eR j)) :=
    fun j => List.get_ofFn _ j
  refine key _ eL eR hnL hnR ρL ρR hw (fun i j hi hj => ?_)
    (fun i => congrArg Prod.snd (hgL i)) (fun j => congrArg Prod.snd (hgR j)) G hG
  have h1 : (mkWord ρL ρR xL xR).xL i = xL ⟨0, hnL⟩ :=
    (congrArg Prod.fst (hgL i)).trans (congrArg xL (Fin.ext hi))
  have h2 : (mkWord ρL ρR xL xR).xR j = xR ⟨0, hnR⟩ :=
    (congrArg Prod.fst (hgR j)).trans (congrArg xR (Fin.ext hj))
  rw [h1, h2]; exact hr

end IGBlueprint.Lib.N8_2Arc
