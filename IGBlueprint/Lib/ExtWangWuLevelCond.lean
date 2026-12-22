import IGBlueprint.Lib.ExtWangWuLevelContact

/-! # The contact step at a fixed time

The reverse line is stopped at a fixed time. Conditionally on the past of its driving data the
frozen chart is constant, the restarted field has the law of the restarted word, and `step_kernel`
applies. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2Fin InteractingSLE IGBlueprint.Lib.N4_6
open IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6RestartGen
open Sec5.Markov Sec7 LocalExt
open InteractingSLE.WangWu (revChartInv negInv negInv_mem_H)
open QuantumZipper (fwdMapInv)

variable {κ : ℝ} {w' : Word} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w'.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w'.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- **Equal stopped histories give equal frozen pasts.** -/
theorem hist_agree {t : ℝ≥0} {ω ω' : Ω}
    (hg : StageLaw.Good κ w' (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω))
    (hg' : StageLaw.Good κ w' (fun t => B t ω') (ζ ω') (fun t => W t ω')
      (fun i t => VL i t ω') (fun j t => VR j t ω'))
    (ht : (t : ℝ≥0∞) < ζ ω) (ht' : (t : ℝ≥0∞) < ζ ω')
    (hK : (stoppedHistory (completedState W VL VR ζ) (fun _ => (t : WithTop ℝ≥0)) ω).2 =
      (stoppedHistory (completedState W VL VR ζ) (fun _ => (t : WithTop ℝ≥0)) ω').2) :
    (∀ s ≤ t, (stageOfC w' W VL VR ζ ω).W s = (stageOfC w' W VL VR ζ ω').W s) ∧
      (stageOfC w' W VL VR ζ ω).reword w' t = (stageOfC w' W VL VR ζ ω').reword w' t := by
  have h1 : ∀ q : ℚ≥0, drivingState W VL VR (min (q : ℝ≥0) t) ω =
      drivingState W VL VR (min (q : ℝ≥0) t) ω' := by
    intro q
    have h2 := congrFun hK q
    change completedState W VL VR ζ (stopAt (fun _ : Ω => (t : WithTop ℝ≥0)) q ω) ω =
      completedState W VL VR ζ (stopAt (fun _ : Ω => (t : WithTop ℝ≥0)) q ω') ω' at h2
    rw [stopAt_of_eq_coe (τ := fun _ : Ω => (t : WithTop ℝ≥0)) (ω := ω) (s := t) rfl,
      stopAt_of_eq_coe (τ := fun _ : Ω => (t : WithTop ℝ≥0)) (ω := ω') (s := t) rfl] at h2
    have h3 : ((min (q : ℝ≥0) t : ℝ≥0) : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 (min_le_right _ _)
    unfold completedState at h2
    rwa [if_pos (h3.trans_lt ht), if_pos (h3.trans_lt ht')] at h2
  constructor
  · have h2 : (fun s : ℝ≥0 => (stageOfC w' W VL VR ζ ω).W (min s t)) =
        fun s : ℝ≥0 => (stageOfC w' W VL VR ζ ω').W (min s t) := by
      refine Continuous.ext_on dense_range_coe_nnrat
        (hg.1.1.comp (continuous_id.min continuous_const))
        (hg'.1.1.comp (continuous_id.min continuous_const)) ?_
      rintro _ ⟨q, rfl⟩
      have h3 : ((min (q : ℝ≥0) t : ℝ≥0) : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 (min_le_right _ _)
      have e1 : (stageOfC w' W VL VR ζ ω).W (min (q : ℝ≥0) t) = W (min (q : ℝ≥0) t) ω :=
        (hg.2.2 _ (h3.trans_lt ht)).1
      have e2 : (stageOfC w' W VL VR ζ ω').W (min (q : ℝ≥0) t) = W (min (q : ℝ≥0) t) ω' :=
        (hg'.2.2 _ (h3.trans_lt ht')).1
      exact e1.trans ((congrArg Prod.fst (h1 q)).trans e2.symm)
    intro s hs
    have := congrFun h2 s
    simpa only [min_eq_left hs] using this
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    have h2 := h1 n
    have hq : t < (((n : ℚ≥0) : ℝ≥0)) := by simpa using hn
    rw [min_eq_right hq.le] at h2
    rw [reword_eq_of_good hg ht, reword_eq_of_good hg' ht', h2]

theorem extendFrom_congr' {f g : ℂ → ℂ} {S : Set ℂ} (h : EqOn f g S) (x : ℂ) :
    extendFrom S f x = extendFrom S g x := by
  unfold extendFrom limUnder
  rw [Filter.map_congr (eventuallyEq_nhdsWithin_of_eqOn h)]

/-- The tip of a global stage from its chart. -/
theorem tip_eq {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hg : a.generated)
    (hl : a.life = ⊤) (t : ℝ≥0) :
    extendFrom QuantumZipper.H (fwdMapInv a.toDrive.realDriver t) 0 = a.η t := by
  have hη : InteractingSLE.IsLoewnerTrace a.toDrive.realDriver (fun s : ℝ => a.η s.toNNReal) := by
    have h1 := hg.1
    rw [hl] at h1
    exact InteractingSLE.isLoewnerTrace_of_isGeneratingTrace h1
  have := InteractingSLE.WangWu.extendFrom_zero hη (hW.comp continuous_real_toNNReal)
    (by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hW0]) t.coe_nonneg
  rwa [Real.toNNReal_coe] at this

section Kernel
variable [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {f : Ω → HField} {w : Word}

/-- The restart at a stopping time, with its past event. -/
theorem restart_full (hκ : 0 < κ) (hw : w'.ordered)
    (hC : IsOptionalHullCoupling κ w'.xL w'.xR w'.ρL w'.ρR P 𝓕 W VL VR B ζ f)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    ∃ K : Ω → DrivingHist w'.left.length w'.right.length, Measurable[hT.measurableSpace] K ∧
    ∃ R : Restart κ w'.left.length w'.right.length hT.measurableSpace P,
      R.F = {ω | (T ω : ℝ≥0∞) < ζ ω} ∧
      ∀ᵐ ω ∂P, 0 < T ω → (T ω : ℝ≥0∞) < ζ ω →
        K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω ∧
        R.u ω = (stageOfC w' W VL VR ζ ω).reword w' (T ω) ∧
        R.Y ω = ((stageOfC w' W VL VR ζ ω).liftedFuture (T ω),
          (stageOfC w' W VL VR ζ ω).active κ (f ω) (T ω)) := by
  obtain ⟨K, hKm, hK, R, hRF, hRY, hRu⟩ := restart_at hκ hC hX T hT
  let A := stageOfC w' W VL VR ζ
  let D := pvStage w' W VL VR ζ T
  refine ⟨K, hKm, R, hRF, ?_⟩
  filter_upwards [ae_stageOfC_gen hκ hw hC, ae_good_stageOfC hκ hC,
    ae_pvStage_gen hκ hC hX T hT K hKm hK, hC.1.2.2.2.2, hK, hRu]
    with ω hA hgood hD hp hKω hu hT0 ht
  have hD' : D ω ∈ Gen := hD ht
  have ha : (A ω).generated := generated_of_mem hA
  have hb : (D ω).generated := generated_of_mem hD'
  have hs := N4_6RestartActual.pvStage_driver_eq (T := T) hp hgood ht
  have hpath := N4_6Lifted.liftedFuture_eq ha hb hA.1.1.1 hD'.1.1.1 hA.1.2.1 hD'.1.2.1
    hT0 ht (show (D ω).life = (A ω).life - T ω from rfl) (fun s _ => congrFun hs s)
  have hfield := N4_6Active.restartField_eq_active (T := T) (f ω) hp hgood ht
  refine ⟨hKω ht, (hu ht).trans (reword_eq_of_good hgood ht).symm, ?_⟩
  rw [hRY]
  change (Curve.ofRaw (PathMeasurable.raw (D ω)), restartField κ (f ω, K ω)) = _
  rw [hKω ht, ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb), ← hpath, hfield]

/-- **The contact step at a fixed time**, on a coupling. -/
theorem coupling_contact (h41 : Local41 4) (hw : w.ready) (hw' : w'.ordered) (hT : Turned w w')
    (h0L : (0 : ℝ) ∈ w'.sites .left) (h0R : (0 : ℝ) ∈ w'.sites .right)
    (hturn : (w'.field 4).map N7_1F.turn = w.field 4)
    (hC : IsOptionalHullCoupling 4 w'.xL w'.xR w'.ρL w'.ρR P 𝓕 W VL VR B ζ f)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, Contact w t (stageOfC w' W VL VR ζ ω, f ω) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hTs : IsStoppingTime (drivingFiltration P hX) fun _ : Ω => (t : WithTop ℝ≥0) :=
    isStoppingTime_const _ t
  obtain ⟨K, hKm, R, hRF, hR⟩ := restart_full h4 hw' hC hX (fun _ => t) hTs
  obtain ⟨Φ⟩ := nonempty_fam h41 hw
  set A := stageOfC w' W VL VR ζ with hA
  have hAm : Measurable fun ω => (A ω, f ω) := (measurable_stageOfC hC).prodMk hC.2.1
  -- the law of the field
  have hflaw : P.map f = w'.field 4 := by
    have h1 : P.map (fun ω => (A ω, f ω)) = coupled 4 w' := by
      have h2 := isCoupledLaw_of_coupling h4 hw' hC
      obtain ⟨ν, -, hu⟩ := (N2_3.clause1 4 h4 w' hw').1
      exact (hu _ h2).trans (hu _ (Classical.epsilon_spec (p := IsCoupledLaw 4 w') ⟨_, h2⟩)).symm
    rw [← N37_3.coupled_snd h4 hw', ← h1, Measure.map_map measurable_snd hAm]
    rfl
  have hgood : ∀ᵐ ω ∂P, Φ.good (N7_1F.turn (f ω)) := by
    have h1 := Φ.ae_good h4 hw.1
    rw [← hturn, ← hflaw, Measure.map_map N7_1F.measurable_turn hC.2.1] at h1
    exact ae_of_ae_map (N7_1F.measurable_turn.comp hC.2.1).aemeasurable h1
  -- the facts under the kernel
  have hall : ∀ᵐ ω ∂P, A ω ∈ Gen ∧ StageLaw.Good 4 w' (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) ∧ Φ.good (N7_1F.turn (f ω)) ∧
      ((t : ℝ≥0∞) < ζ ω →
        K ω = stoppedHistory (completedState W VL VR ζ) (fun _ => (t : WithTop ℝ≥0)) ω ∧
        ω ∈ R.F ∧ R.u ω = (A ω).reword w' t ∧
        R.Y ω = ((A ω).liftedFuture t, (A ω).active 4 (f ω) t)) := by
    filter_upwards [ae_stageOfC_gen h4 hw' hC, ae_good_stageOfC h4 hC, hgood, hR]
      with ω h1 h2 h3 h5
    refine ⟨h1, h2, h3, fun h6 => ?_⟩
    obtain ⟨a1, a3, a4⟩ := h5 ht h6
    exact ⟨a1, hRF ▸ h6, a3, a4⟩
  have hum : Measurable[hTs.measurableSpace] fun ω => encN w'.left.length w'.right.length (R.u ω) :=
    (measurable_encN _ _).comp R.mu
  have hE := (measurableSet_contact hw.1 t).preimage hAm
  refine Sec5.Lemma56Stages.ae_of_ae_condExpKernel R.le hE ?_
  filter_upwards [InteractingSLE.KernelTower.ae_ae_condExpKernel_of_ae (P := P) R.le hall, R.law,
    Aux122Disint.ae_ae_condExpKernel_eq (P := P) R.le (measurable_snd.comp hKm),
    Lemma725RefK2.ae_ae_condExpKernel_eq_self (P := P) R.le hum,
    Aux122Disint.ae_ae_condExpKernel_mem (P := P) R.le R.mF.compl,
    Aux122Disint.ae_ae_condExpKernel_mem (P := P) R.le R.mF] with ω₀ k1 k2 k3 k4 k5 k6
  by_cases hex : ∃ ω₁, (A ω₁ ∈ Gen ∧ StageLaw.Good 4 w' (fun t => B t ω₁) (ζ ω₁)
      (fun t => W t ω₁) (fun i t => VL i t ω₁) (fun j t => VR j t ω₁) ∧
      Φ.good (N7_1F.turn (f ω₁)) ∧
      ((t : ℝ≥0∞) < ζ ω₁ →
        K ω₁ = stoppedHistory (completedState W VL VR ζ) (fun _ => (t : WithTop ℝ≥0)) ω₁ ∧
        ω₁ ∈ R.F ∧ R.u ω₁ = (A ω₁).reword w' t ∧
        R.Y ω₁ = ((A ω₁).liftedFuture t, (A ω₁).active 4 (f ω₁) t))) ∧
      (K ω₁).2 = (K ω₀).2 ∧ encN w'.left.length w'.right.length (R.u ω₁) =
        encN w'.left.length w'.right.length (R.u ω₀) ∧ (ω₀ ∈ R.Fᶜ → ω₁ ∈ R.Fᶜ) ∧
      (A ω₁).life = ⊤ ∧ (A ω₁).η t ∈ H
  swap
  · have k5' : ∀ᵐ ω ∂condExpKernel P hTs.measurableSpace ω₀, ω₀ ∈ R.Fᶜ → ω ∈ R.Fᶜ := by
      by_cases h : ω₀ ∈ R.Fᶜ
      · exact (k5 h).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h' => absurd h' h
    filter_upwards [k1, k3, k4, k5'] with ω a1 a2 a3 a4
    intro hl hH
    exact absurd ⟨ω, a1, a2, a3, a4, hl, hH⟩ hex
  obtain ⟨ω₁, ⟨hG, hg, -, hid⟩, hK1, hu1, hF1, hl, hH⟩ := hex
  have hlt : (t : ℝ≥0∞) < ζ ω₁ := by
    show (t : ℝ≥0∞) < (A ω₁).life
    rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨b1, b2, b3, -⟩ := hid hlt
  have hF0 : ω₀ ∈ R.F := by
    by_contra h
    exact hF1 h b2
  have hu0 : R.u ω₀ = (A ω₁).reword w' t := by
    rw [← b3, ← wordOf_encN (R.lenL ω₀) (R.lenR ω₀), ← hu1, wordOf_encN (R.lenL ω₁) (R.lenR ω₁)]
  have hWc : Continuous (A ω₁).W := hG.1.1.1
  have hW0 : (A ω₁).W 0 = 0 := hG.1.2.1
  have hgen := generated_of_mem hG
  have himg := N4_6ForwardMarks.force_images_actual hWc hg.2.1 hlt
  have hcut : Cut w' (A ω₁) t := ⟨hWc, hW0, hgen, ht, hlt, hH, himg.1, himg.2, hw',
    (N15_1M.ready_reword_of_path hg.2.1 hlt).1⟩
  have hlaw := k2 hF0 (hu0 ▸ hcut.ord')
  rw [hu0] at hlaw
  set μ := condExpKernel P hTs.measurableSpace ω₀ with hμ
  have k1' : ∀ᵐ ω ∂μ, Φ.good (N7_1F.turn (f ω)) := by
    filter_upwards [k1] with ω h using h.2.2.1
  have hgm : AEMeasurable (fun ω => N7_1F.turn (R.Y ω).2) μ :=
    (N7_1F.measurable_turn.comp (measurable_snd.comp R.mY)).aemeasurable
  have hpr : IsProbabilityMeasure (((A ω₁).reword w' t).field 4) := by
    rw [← N37_3.paired_snd h4 hcut.ord', ← hlaw, Measure.map_map measurable_snd R.mY]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_snd.comp R.mY).aemeasurable).2
      inferInstance
  have hglaw : μ.map (fun ω => N7_1F.turn (R.Y ω).2) = ((A ω₁).reword w' t).check.field 4 := by
    have e1 : ((((A ω₁).reword w' t).field 4).map N7_1F.turn) =
        ((A ω₁).reword w' t).check.field 4 :=
      N14_1.map_eq_word_field_of_boundary (N7_1F.gff_check 4 _ hcut.ord') 4 _ subset_rfl
        fun _ _ => rfl
    rw [← e1, ← N37_3.paired_snd h4 hcut.ord', ← hlaw,
      Measure.map_map measurable_snd R.mY,
      Measure.map_map N7_1F.measurable_turn (measurable_snd.comp R.mY)]
    rfl
  -- the frozen past
  have hsame : ∀ ω, (A ω ∈ Gen ∧ StageLaw.Good 4 w' (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) ∧ Φ.good (N7_1F.turn (f ω)) ∧
      ((t : ℝ≥0∞) < ζ ω →
        K ω = stoppedHistory (completedState W VL VR ζ) (fun _ => (t : WithTop ℝ≥0)) ω ∧
        ω ∈ R.F ∧ R.u ω = (A ω).reword w' t ∧
        R.Y ω = ((A ω).liftedFuture t, (A ω).active 4 (f ω) t))) → (K ω).2 = (K ω₀).2 →
      (t : ℝ≥0∞) < ζ ω →
      EqOn (fwdMapInv (A ω).toDrive.realDriver t) (fwdMapInv (A ω₁).toDrive.realDriver t)
        QuantumZipper.H := by
    intro ω h1 h2 h3
    have h5 := (hist_agree (κ := 4) h1.2.1 hg h3 hlt
      (((congrArg Prod.snd (h1.2.2.2 h3).1).symm.trans h2).trans (hK1.symm.trans (congrArg Prod.snd b1)))).1
    refine QuantumZipper.ESM.fwdMapInv_eqOn_of_drive_eqOn
      (h1.1.1.1.1.comp continuous_real_toNNReal) (hWc.comp continuous_real_toNNReal) ?_ ?_
      t.coe_nonneg fun r hr => h5 _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
    · show (A ω).W (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]; exact h1.1.1.2.1
    · show (A ω₁).W (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero, hW0]
  have halive : ∀ᵐ ω ∂μ, (t : ℝ≥0∞) < ζ ω := by
    filter_upwards [k6 hF0] with ω hω
    rwa [hRF] at hω
  have hstep := step_kernel h41 hcut hl hT hw h0L h0R Φ (h := fun ω => N7_1F.turn (f ω)) hgm hglaw
    (by
      filter_upwards [k1, k3, halive] with ω h1 h2 h3
      rw [(h1.2.2.2 h3).2.2.2, turn_active (h1.1.1.1.1.comp continuous_real_toNNReal) (by
        show (A ω).W (0 : ℝ).toNNReal = 0
        rw [Real.toNNReal_zero]; exact h1.1.1.2.1)]
      refine pull_congr (fun z hz => ?_) _
      show negInv _ = negInv _
      rw [hsame ω h1 h2 h3 (negInv_mem_H hz)]) k1'
  filter_upwards [hstep, k1, k3] with ω h1 h2 h3
  intro hl' hH' hp
  have hlt' : (t : ℝ≥0∞) < ζ ω := by
    show (t : ℝ≥0∞) < (A ω).life
    rw [show (A ω).life = ⊤ from hl']; exact ENNReal.coe_lt_top
  have e : (A ω).η t = (A ω₁).η t := by
    rw [← tip_eq h2.1.1.1.1 h2.1.1.2.1 (generated_of_mem h2.1) hl' t,
      ← tip_eq hWc hW0 hgen hl t]
    exact extendFrom_congr' (hsame ω h2 h3 hlt') 0
  show exchange (pt ((A ω).η t)) ∈ _
  rw [e]
  exact h1 hp

end Kernel

end IGBlueprint.Lib.ExtWangWuLevel
