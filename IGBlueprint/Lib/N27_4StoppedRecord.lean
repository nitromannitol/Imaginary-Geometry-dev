import IGBlueprint.Lib.N27_4StoppedAc

/-!
# Node 27.4: the receiver of a stopped branch together with a record of the past

* `ae_boundary_receiving_record`: a set of records, segments and fields whose sections are null for the
  local reference law is avoided at every landing, with the record read from the history.
* `histArg`: the angle of an observed local record as a Borel function of the history.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6Receiving IGBlueprint.Lib.N4_6ReceivingCode
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6HistoryForward IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6BoundaryFamily
open IGBlueprint.Lib.N2_3KK
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open QuantumZipper (H Hbar)

theorem ae_boundary_receiving_record {X : Type} [MeasurableSpace X] {k d : ℝ} {e : Side} (hk : flowing k) (hd : 0 < d)
    (F : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
          (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℂ)
    (arg : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
            (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℝ)
    (hF : Measurable fun p : DrivingHist _ _ × ℂ => F p.1 p.2)
    (harg : Measurable fun p : DrivingHist _ _ × ℂ => arg p.1 p.2)
    (J : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
          (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → X)
    (hJ : Measurable J)
    {S : Set (X × Curve × Fld (hCap 2))} (hS : MeasurableSet S)
    (h0 : ∀ i : X, localReference k (Word.one e.opp 0 (d / lam k - 2))
      (Prod.mk i ⁻¹' S) = 0) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    let w_p := Word.one e.opp 0 (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
      (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
    (∀ (i : X) (L : Launch), L.word = w_p → L.valid N →
      (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
      ∀ᵐ z ∂paired k L.word,
        (i, L.segment N z.1, castCap (L.localField N k z.2)) ∉ S) ∧
    ∀ᵐ p ∂coupled k w_q, ∀ τ : ℝ≥0, p.1.landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K : DrivingHist w_q.left.length w_q.right.length,
        (histTime K = τ ∧ ∀ s, (histStage K).η s = p.1.η (min s τ)) ∧
        histPrefix K = p.1.segment τ ∧ histChart K = N37_3.lchart p.1.toDrive.realDriver τ ∧
        ∀ L : Launch, L.word = p.1.reword w_q τ → L.word = w_p → L.valid N →
          (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
          EqOn (F K) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (J K, L.segment N (p.1.liftedFuture τ), castCap (L.localField N k (p.1.active k p.2 τ))) ∉ S := by
  intro w_q w_p N castCap
  have hm : -2 < d / lam k - 2 := by linarith [div_pos hd (N4_3.lam_pos hk.1)]
  have hwq_ord : w_q.ordered := word_one_shifted_ordered e.opp _
  have hN_val : N.valid := N6_3Nest.semiNest_valid one_pos
  have hcast_eq : N.middle.inside = hCap 2 := by change hCap (2 * 1) = hCap 2; norm_num
  have hcast_m : Measurable castCap := measurable_cast_fld hcast_eq
  have initial : ∀ (i : X) (L : Launch), L.word = w_p → L.valid N →
      (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
      ∀ᵐ z ∂paired k L.word, (i, L.segment N z.1, castCap (L.localField N k z.2)) ∉ S := by
    intro i L hLwp hLval hLmatch
    have hSi : MeasurableSet (Prod.mk i ⁻¹' S) := measurable_prodMk_left hS
    have hac := launch_experiment_ac_localReference hk hm hLwp hLval hLmatch
    have h0_exp : ((L.experiment N k).map (Prod.map id castCap)) (Prod.mk i ⁻¹' S) = 0 := hac (h0 i)
    have hobs_aem : AEMeasurable (fun z : Curve × HField => (L.segment N z.1, L.localField N k z.2))
        (paired k L.word) := N4_1.experiment_aemeasurable hN_val hLval hk.1
    have hcomp_aem : AEMeasurable (fun z : Curve × HField =>
        (L.segment N z.1, castCap (L.localField N k z.2))) (paired k L.word) :=
      (measurable_id.prodMap hcast_m).aemeasurable.comp_aemeasurable hobs_aem
    have h0_pair : (paired k L.word).map (fun z : Curve × HField =>
        (L.segment N z.1, castCap (L.localField N k z.2))) (Prod.mk i ⁻¹' S) = 0 := by
      unfold Launch.experiment at h0_exp
      rwa [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hcast_m).aemeasurable
        hobs_aem] at h0_exp
    rw [Measure.map_apply_of_aemeasurable hcomp_aem hSi] at h0_pair
    exact measure_eq_zero_iff_ae_notMem.1 h0_pair
  refine ⟨initial, ?_⟩
  -- The receiving code of the chart data.
  obtain ⟨S_c, E_c, hSm, hEm, hEc⟩ := exists_receiving_code hN_val k hF harg
  -- The canonical coupling.
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w_q.ρL) (ρR := w_q.ρR) hk.1 hwq_ord
  let πc : Measure (XCode w_q.left.length w_q.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure πc := by unfold πc; infer_instance
  let P := liftμ.{0} πc
  let Ω := ULift.{0} (XCode w_q.left.length w_q.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w_q.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w_q.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let Q := stageOfC w_q W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk.1 hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T (i : ℚ × ℕ) (ω : Ω) := landingStopN (Q ω) (i.1 : ℝ).toNNReal i.2
  have hs (i : ℚ × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) :=
    isStoppingTime_landingStopN hk.1 hwq_ord hC hX _ _
  choose K hKm R hR using fun i => restart_identified_with_history hk.1 hwq_ord hC hX (T i) (hs i)
  -- The receiving test of the set avoiding `S`.
  let D : Set (DrivingHist w_q.left.length w_q.right.length × (Curve × HField)) :=
    {p | p.2.1.start = pt 0 ∧ p.2.1.trace ⊆ closure half ∧
      (J p.1, S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2))) ∉ S}
  have hD_m : MeasurableSet D := by
    have hgeom : MeasurableSet {c : Curve | c.start = pt 0 ∧ c.trace ⊆ closure half} :=
      (N4_3Start.measurableSet_start (pt 0)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have hobs_m : Measurable (fun p : DrivingHist _ _ × (Curve × HField) =>
        (J p.1, S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2)))) :=
      (hJ.comp measurable_fst).prodMk ((hSm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hcast_m.comp (hEm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
    refine (((measurable_fst.comp measurable_snd) hgeom).inter (hobs_m hS).compl).congr ?_
    ext q
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hTests := ae_receiving_tests (m := fun i : ℚ × ℕ => (hs i).measurableSpace) R K hKm
    (fun _ => D) (fun _ => hD_m)
  have hA (ω : Ω) : Q ω = (canonPair w_q (ω.1.down, ω.2)).1 := by unfold Q canonPair stageOfC stageN; congr 1
  have hGen := ae_stageOfC_gen hk.1 hwq_ord hC
  have hGood := ae_good_stageOfC hk.1 hC
  have hlift : ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, (Q ω).landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K₀ : DrivingHist w_q.left.length w_q.right.length,
        (histTime K₀ = τ ∧ ∀ s, (histStage K₀).η s = (Q ω).η (min s τ)) ∧
        histPrefix K₀ = (Q ω).segment τ ∧ histChart K₀ = N37_3.lchart (Q ω).toDrive.realDriver τ ∧
        ∀ L : Launch, L.word = (Q ω).reword w_q τ → L.word = w_p → L.valid N →
          (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
          EqOn (F K₀) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K₀) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K₀ u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (J K₀, L.segment N ((Q ω).liftedFuture τ),
            castCap (L.localField N k ((Q ω).active k (h ω) τ))) ∉ S := by
    filter_upwards [ae_all_iff.2 hR, hTests, hGen, hGood, hC.1.2.2.2.2] with ω hRω hTω hg hgood hp τ hτ
    have hgen := generated_of_mem hg
    obtain ⟨hτ0, hτalive, j, hj⟩ := exists_landing_stop_index hgen hτ
    have hTe : T j ω = τ := hj
    obtain ⟨hK, -, -, -, -, -, hRF, hRu, hRY⟩ := hRω j (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    rw [hTe] at hRu hRY
    have hp' : IsIntegratedSLEPath k w_q.xL w_q.xR w_q.ρL w_q.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω) := hp
    have hprefix := histPrefix_eq (T := T j) hgen hp' hgood (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    have hchart := histChart_eq_stage (T := T j) hp' hgood (hTe.symm ▸ hτalive)
    have hstage := histStage_read (T := T j) hgen hp' hgood (hTe.symm ▸ hτalive)
    rw [← hK, hTe] at hprefix hchart hstage
    refine ⟨K j ω, hstage, hprefix, hchart, fun L hword hLwp hLval hLmatch hF' harg' hlim => ?_⟩
    obtain ⟨hSeg, hField⟩ := hEc (K j ω) L hLval hF' harg' hlim
    have hfull : ∀ᵐ z ∂paired k ((R j).u ω), (K j ω, z) ∈ D := by
      have hu_eq : (R j).u ω = L.word := hRu.trans hword.symm
      rw [hu_eq]
      have hnotS := initial (J (K j ω)) L hLwp hLval hLmatch
      filter_upwards [N4_1.ae_paired_geom hk.1 hLval.1.1, hnotS] with z hz hzn
      refine ⟨hz.1, hz.2, ?_⟩
      rwa [hSeg z.1 hz.1 hz.2, hField z.2]
    have hu_ord : ((R j).u ω).ordered := by rw [hRu, ← hword]; exact hLval.1.1
    obtain ⟨hc0, hct, hnotS⟩ := hTω j hRF hu_ord hfull
    rw [hSeg ((R j).Y ω).1 hc0 hct, hField ((R j).Y ω).2, hRY] at hnotS
    exact hnotS
  refine ae_coupled_of_canon hk.1 hwq_ord hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

/-! ### The angle of an observed record on histories -/

variable {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col} (Ψ : Fld p.obsWin → Curve × Curve)

/-- The canonical logarithm of the derivative of the hull map, zero on the filled hull. -/
def hullLog (K : Set ℂ) (ζ : ℂ) : ℂ :=
  if ζ ∈ H \ InteractingSLE.fillH K then
    InteractingSLE.Restart.canonDerivLog (InteractingSLE.fillH K) ζ else 0

theorem localRec_cdlK_eq_hullLog (j : LocalRecSpec p) (w : Fld p.obsWin) :
    localRec_cdlK Ψ j w = hullLog (localRec_Ksafe Ψ j w) := by
  funext ζ
  by_cases hz : ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)
  · have hmem : w ∈ {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')} := hz
    rw [localRec_cdlK, indicator_of_mem hmem, hullLog, if_pos hz]
  · have hmem : w ∉ {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')} := hz
    rw [localRec_cdlK, indicator_of_notMem hmem, hullLog, if_neg hz]

theorem measurable_hullLog {Ω : Type*} [MeasurableSpace Ω] {K : Ω → Set ℂ}
    (hd : Restart.IsDyadicHitMeasurable K) (hc : ∀ ω, IsCompact (K ω))
    (hp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf)) (ζ : ℂ) :
    Measurable fun ω => hullLog (K ω) ζ := by
  have h := Restart.measurable_indicator_canonDerivLog hd hc hp ζ
  have he : (fun ω => hullLog (K ω) ζ) =
      {ω | ζ ∈ H \ InteractingSLE.fillH (K ω)}.indicator
        fun ω => InteractingSLE.Restart.canonDerivLog (InteractingSLE.fillH (K ω)) ζ := by
    funext ω
    by_cases hz : ζ ∈ H \ InteractingSLE.fillH (K ω)
    · have hmem : ω ∈ {ω | ζ ∈ H \ InteractingSLE.fillH (K ω)} := hz
      rw [indicator_of_mem hmem, hullLog, if_pos hz]
    · have hmem : ω ∉ {ω | ζ ∈ H \ InteractingSLE.fillH (K ω)} := hz
      rw [indicator_of_notMem hmem, hullLog, if_neg hz]
  rw [he]
  exact h

/-- The half-plane point of a local record computed from a history. -/
def histInv (j : LocalRecSpec p) (a : Curve) (f₀Inv Φ_qInv : ℂ → ℂ) (V : Set ℂ) {nL nR : ℕ}
    (K : DrivingHist nL nR) (z : ℂ) : ℂ :=
  hullInv (histHull j a (f₀Inv ∘ Φ_qInv) V K)
    (hullTip (histHull j a (f₀Inv ∘ Φ_qInv) V K)
      (rotMobiusDiskToH j.D (pythUnit j.u) (f₀Inv (Φ_qInv ((histStage K).η (histTime K))))))
    (j.q_scale : ℂ) z

/-- The angle of a local record computed from a history. -/
def histArg (j : LocalRecSpec p) (a : Curve) (f₀Inv Φ_qInv : ℂ → ℂ) (V : Set ℂ) {nL nR : ℕ}
    (K : DrivingHist nL nR) (z : ℂ) : ℝ :=
  rotMobiusArg (pythUnit j.u) (histInv j a f₀Inv Φ_qInv V K z) -
    (limUnder atTop fun m => hullLog (histHull j a (f₀Inv ∘ Φ_qInv) V K)
      (gridPt m (histInv j a f₀Inv Φ_qInv V K z))).im + (j.n_cal : ℝ) * fullTurn

theorem measurable_histArg (nL nR : ℕ) (j : LocalRecSpec p) (a : Curve) {f₀Inv Φ_qInv : ℂ → ℂ}
    {V : Set ℂ} (hV : IsOpen V) (hΦqInv_m : Measurable Φ_qInv) (hf₀Inv_m : Measurable f₀Inv)
    (hΦf_cont : ContinuousOn (f₀Inv ∘ Φ_qInv) V) (z : ℂ) :
    Measurable fun K : DrivingHist nL nR => histArg j a f₀Inv Φ_qInv V K z := by
  obtain ⟨hKh_d, hKh_c, hKh_p⟩ := histHull_spec nL nR j a hV hΦf_cont
  have hmob_m : Measurable (rotMobiusDiskToH j.D (pythUnit j.u)) := by
    unfold rotMobiusDiskToH mobiusDiskToH rotToNorth
    fun_prop
  have hxT_m := measurable_hullTip hKh_d hKh_c hKh_p
    (hmob_m.comp (measurable_histTip_point (nL := nL) (nR := nR) hΦqInv_m hf₀Inv_m))
  have hinv_m : Measurable fun K : DrivingHist nL nR => histInv j a f₀Inv Φ_qInv V K z :=
    measurable_hullInv hKh_d hKh_c hKh_p hxT_m (j.q_scale : ℂ) z
  have hrm_m : Measurable (rotMobiusArg (pythUnit j.u)) := by
    unfold rotMobiusArg
    exact measurable_const.sub (measurable_const.mul
      (Complex.measurable_arg.comp (measurable_id.add measurable_const)))
  have hlim_m : Measurable fun K : DrivingHist nL nR =>
      (limUnder atTop fun m => hullLog (histHull j a (f₀Inv ∘ Φ_qInv) V K)
        (gridPt m (histInv j a f₀Inv Φ_qInv V K z))).im := by
    refine Complex.measurable_im.comp
      (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
    exact measurable_of_countable_range_comp
      (f := fun K : DrivingHist nL nR => gridPt m (histInv j a f₀Inv Φ_qInv V K z))
      (g := fun q K => hullLog (histHull j a (f₀Inv ∘ Φ_qInv) V K) q)
      ((measurable_gridPt m).comp hinv_m)
      ((countable_range_gridPt m).mono (by rintro _ ⟨w, rfl⟩; exact mem_range_self _))
      (fun q _ => measurable_hullLog hKh_d hKh_c hKh_p q)
  exact ((hrm_m.comp hinv_m).sub hlim_m).add measurable_const

/-- When the history produces the observed prefix and tip, it produces the angle of the record. -/
theorem histArg_eq {nL nR : ℕ} (j : LocalRecSpec p) (a : Curve) (f₀Inv Φ_qInv : ℂ → ℂ) (V : Set ℂ)
    (K : DrivingHist nL nR) (w : Fld p.obsWin)
    (hpre : localRec_Kpre Ψ j w = histPre j a (f₀Inv ∘ Φ_qInv) V K)
    (htip : value ((Ψ w).2.run (localRec_tRec Ψ j w)) = f₀Inv (Φ_qInv ((histStage K).η (histTime K))))
    (z : ℂ) : histArg j a f₀Inv Φ_qInv V K z = localRec_arg Ψ j w z := by
  have hKh : histHull j a (f₀Inv ∘ Φ_qInv) V K = localRec_Ksafe Ψ j w := by
    show safeHull (closure (histPre j a (f₀Inv ∘ Φ_qInv) V K)) = safeHull (localRec_Kpre Ψ j w)
    rw [← hpre, (localRec_Kpre_isCompact Ψ j w).isClosed.closure_eq]
  have hz : histInv j a f₀Inv Φ_qInv V K z = localRec_ζInv Ψ j w z :=
    hullInv_histHull_eq Ψ j a (f₀Inv ∘ Φ_qInv) V K w hpre htip z
  unfold histArg localRec_arg
  rw [hz, hKh, localRec_cdlK_eq_hullLog]

end IGBlueprint.Lib.N27_4
