import IGBlueprint.Lib.N9_4MirrorWalk
import IGBlueprint.Lib.N6_5Mirror

/-! # The right-side shield law is the mirror of the left-side one -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N9_4Mirror

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4 InteractingSLE
open IGBlueprint.Lib.N3_2 (wallChart fillChart fill_at fill_cont)

theorem rev_mirror {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map mirror).rev = (c.rev).map mirror :=
  N3_2.rev_map isClosed_closure.isCompact hc continuous_mirror.continuousOn

theorem trace_mirror_sub {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map mirror).trace ⊆ closure half := by
  rw [N15_5.trace_mirror]
  exact (Set.image_mono hc).trans mirror_closure_half.image_subset

theorem revEx_mirror {c : Curve} (hc : c.trace ⊆ closure half) :
    revEx (c.map mirror) = (revEx c).map mirror := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hr : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hc
  have hm : ContinuousOn mirror (closure half) := continuous_mirror.continuousOn
  have he : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  unfold revEx
  rw [rev_mirror hc, N17_2Chart.map_map hK hK hr hm mirror_closure_half he,
    N17_2Chart.map_map hK hK hr he N3_2.mapsTo_exchange hm]
  exact N17_2Chart.map_congr hr fun z _ => (N6_5.mirror_exchange z).symm

theorem revEx_trace {c : Curve} (hc : c.trace ⊆ closure half) :
    (revEx c).trace ⊆ closure half := by
  have hr : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hc
  unfold revEx
  rw [N4_1.trace_map_compact isClosed_closure.isCompact hr N17_2Rev.continuous_exchange.continuousOn]
  exact (Set.image_mono hr).trans N3_2.mapsTo_exchange.image_subset

/-- Pasting into the pocket of a mirrored curve is the mirror of pasting. -/
theorem pocketTransport_mirror {s : Side} {U Y : Curve} (hU : FreeOn s.opp U)
    (hY : Y.trace ⊆ closure half) :
    pocketTransport s.opp (U.map mirror) (Y.map mirror) = (pocketTransport s U Y).map mirror := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hm : ContinuousOn mirror (closure half) := continuous_mirror.continuousOn
  have hYm := trace_mirror_sub hY
  set F := fillChart (wallChart s.opp U) with hF
  set F' := fillChart (wallChart s (U.map mirror)) with hF'
  have hFc : ContinuousOn F (closure half) := fill_cont _
  have hF'c : ContinuousOn F' (closure half) := fill_cont _
  have hFm : MapsTo F (closure half) (closure half) := by
    have h1 := (N3_2.wallChart_and_fit hU.spec).1
    have hp := (incident_side_of_free hU.simple hU.chord hU.disj).2.1
    intro z hz
    change fillChart (wallChart s.opp U) z ∈ closure half
    rw [h1 hz]
    exact closure_minimal ((N14_1.onSphere_subset_half hp).trans subset_closure) isClosed_closure
      (by rw [← N6_6Branch.closed_image hp]; exact Set.mem_image_of_mem _ hz)
  have hW : EqOn F' (mirror ∘ F ∘ mirror) (closure half) := by
    have h := wallChart_mirror hU
    rwa [opp_opp] at h
  have key : (Y.map mirror).map F' = (Y.map F).map mirror := by
    have hc : ContinuousOn (mirror ∘ F ∘ mirror) (closure half) :=
      continuous_mirror.comp_continuousOn (hFc.comp hm mirror_closure_half)
    rw [N17_2Chart.map_congr hYm hW, N17_2Chart.map_map hK hK hY hm mirror_closure_half hc,
      N17_2Chart.map_map hK hK hY hFc hFm hm]
    refine N17_2Chart.map_congr hY fun z _ => ?_
    simp only [Function.comp_apply, mirror_mirror_point]
  cases s
  · change (if (Y.map mirror).trace ⊆ closure half then (Y.map mirror).map F' else default) =
      (if Y.trace ⊆ closure half then Y.map F else default).map mirror
    rw [if_pos hYm, if_pos hY]
    exact key
  · change (if (Y.map mirror).trace ⊆ closure half then (Y.map mirror).map F' else default) =
      (if Y.trace ⊆ closure half then Y.map F else default).map mirror
    rw [if_pos hYm, if_pos hY]
    exact key

private theorem measurable_section {f : Curve → Curve → Curve}
    (h : Measurable fun x : Curve × Curve => f x.1 x.2) (W : Curve) : Measurable (f W) :=
  h.comp measurable_prodMk_left

/-- The shield law of the other side of the mirrored middle curve is the mirrored shield law. -/
theorem shieldLaw_mirror {k : ℝ} (hk : ordinary k) (h73 : N7_3At k) {s : Side} {u : Wall}
    (hu : u.valid) {M : Curve} (hM : FreeOn s M) :
    shieldLaw k s.opp u (M.map mirror) = (shieldLaw k s u M).map (fun c => c.map mirror) := by
  have hmm : Measurable fun c : Curve => c.map mirror := N15_5.measurable_map_mirror
  have hshield : Measurable (shield) :=
    N17_2Rev.continuous_rev.measurable.comp measurable_snd
  have hM' := hM.mirror
  have hv := inSide_valid_of_free hu hM.simple hM.chord hM.disj
  obtain ⟨hsamp, hP, hgood, -, -, -⟩ := h73 s _ hv
  haveI := hP
  have hMstart : M.start = pt 0 := hM.chord.1
  have hMfin : M.finish = pole := hM.chord.2.1
  set κ1 := upWalkCode k hk.1 s (u, M) with hκ1
  set κ1' := upWalkCode k hk.1 s.opp (u, M.map mirror) with hκ1'
  have hkd : ∀ (t : Side) (N : Curve),
      Measurable fun U : Curve => downWalkCode k hk.1 t u N U := fun t N => by
    have hsampt : Sampler sampleStage := hsamp
    exact measurable_downWalkCode_right hk.1 t hsampt u N
  let κ2 : Kernel Curve Curve := ⟨fun U => downWalkCode k hk.1 s u M U, hkd s M⟩
  let κ2' : Kernel Curve Curve :=
    ⟨fun U => downWalkCode k hk.1 s.opp u (M.map mirror) U, hkd s.opp (M.map mirror)⟩
  haveI : IsMarkovKernel κ2 := ⟨fun U => isProbabilityMeasure_downWalkCode hk.1 s hsamp u M U⟩
  haveI : IsMarkovKernel κ2' :=
    ⟨fun U => isProbabilityMeasure_downWalkCode hk.1 s.opp hsamp u (M.map mirror) U⟩
  haveI : IsProbabilityMeasure κ1 := isProbabilityMeasure_upWalkCode hk.1 s hsamp _
  haveI : IsProbabilityMeasure κ1' := isProbabilityMeasure_upWalkCode hk.1 s.opp hsamp _
  have hc := (bufferedWalks_characterization hk hu h73 hM.simple hM.chord hM.disj).2.2.2.2
  have hc' := (bufferedWalks_characterization (s := s.opp) hk hu h73 hM'.simple hM'.chord
    hM'.disj).2.2.2.2
  have hμ : bufferedWalks k s u M = κ1 ⊗ₘ κ2 := hc
  have hμ' : bufferedWalks k s.opp u (M.map mirror) = κ1' ⊗ₘ κ2' := hc'
  have hv' := inSideCode_mirror hM u
  have hvc : (inSideCode s (u, M)).valid := by
    rw [inSideCode_eq hu hM.simple hM.chord hM.disj]; exact hv
  have hup : κ1' = κ1.map (fun c => c.map mirror) := upWalkCode_mirror hk h73 hM hvc
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hmm hE]
  unfold shieldLaw
  rw [Measure.map_apply hshield hE, Measure.map_apply hshield (hmm hE), hμ, hμ',
    Measure.compProd_apply (hshield hE), Measure.compProd_apply (hshield (hmm hE)), hup,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := κ2') (hshield hE)) hmm]
  obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu h73 hM.simple hM.chord hM.disj
  have hκ1P : κ1 = ((passWord k s (u.inSide (incident M s.sign))).field k).map (fun h =>
      ((upPass k s (u.inSide (incident M s.sign)) h).arc).map (incident M s.sign).chart) := by
    have h1 := upWalkCode_eq hk hu h73 hM.simple hM.chord hM.disj
    rw [hκ1, h1, hbuf, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable haem]
    rfl
  have hfst : AEMeasurable (fun h => ((upPass k s (u.inSide (incident M s.sign)) h).arc).map
      (incident M s.sign).chart) ((passWord k s (u.inSide (incident M s.sign))).field k) :=
    measurable_fst.comp_aemeasurable haem
  have hmeas2 : Measurable fun U : Curve => κ2 U (Prod.mk U ⁻¹' (shield ⁻¹' ((fun c => c.map mirror) ⁻¹' E))) :=
    Kernel.measurable_kernel_prodMk_left (hshield (hmm hE))
  have hmeas1 : Measurable fun U : Curve => κ2' (U.map mirror)
      (Prod.mk (U.map mirror) ⁻¹' (shield ⁻¹' E)) :=
    (Kernel.measurable_kernel_prodMk_left (κ := κ2') (hshield hE)).comp hmm
  rw [hκ1P, lintegral_map' hmeas1.aemeasurable hfst, lintegral_map' hmeas2.aemeasurable hfst]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with h hg
  set U := ((upPass k s (u.inSide (incident M s.sign)) h).arc).map (incident M s.sign).chart
    with hUdef
  have hprops : UpProps s u U := upProps_of_good hu hM.simple hM.chord hM.disj hg.1
  have hNfree : FreeChord s.opp (revEx (pocketPullback s U M)) :=
    revEx_pullback_free (A := upPass k s (u.inSide (incident M s.sign)) h)
      hM.simple hM.chord hM.disj rfl hg.1
  have hMsub : M.trace ⊆ closure (onSphere (incident U s.opp.sign).dom) :=
    (retained_dom_and_M_subset (A := upPass k s (u.inSide (incident M s.sign)) h)
      hM.simple hM.chord hM.disj rfl hg.1).2
  have hUfree : FreeOn s.opp U := ⟨hprops.1.1, hprops.1.2.1, hprops.1.2.2⟩
  have hNon : FreeOn s.opp (revEx (pocketPullback s U M)) := ⟨hNfree.1, hNfree.2.1, hNfree.2.2⟩
  have hPfree := pocketPullback_free hUfree.simple hUfree.chord hUfree.disj hM.simple hMstart
    hMfin hMsub
  have hPtr : (pocketPullback s U M).trace ⊆ closure half := hPfree.2.2.1.2.2
  have hrem : remCode s (u, U) = physRemaining s u U :=
    remCode_eq_physRemaining hUfree.simple hUfree.chord hUfree.disj hprops.2.1
  have hflip : (flipCode (remCode s (u, U))).valid := by
    rw [hrem, flipCode_eq hprops.2.1.1]; exact Wall.valid_flip hprops.2.1.1
  have hv2 : (inSideCode s.opp (flipCode (remCode s (u, U)),
      revEx (pocketPullback s U M))).valid := by
    rw [inSideCode_eq hflip hNon.simple hNon.chord hNon.disj]
    exact inSide_valid_of_free hflip hNon.simple hNon.chord hNon.disj
  have hinput : revEx (pocketPullback s.opp (U.map mirror) (M.map mirror)) =
      (revEx (pocketPullback s U M)).map mirror := by
    rw [pocketPullback_mirror hUfree hM.simple hMstart hMfin hMsub, revEx_mirror hPtr]
  have hup2 := upWalkCode_mirror hk h73 (s := s.opp) (u := flipCode (remCode s (u, U)))
    (M := revEx (pocketPullback s U M)) hNon hv2
  rw [opp_opp] at hup2
  have hd' : κ2' (U.map mirror) = (upWalkCode k hk.1 s (flipCode (remCode s (u, U)),
      (revEx (pocketPullback s U M)).map mirror)).map
      (downTransport s.opp (U.map mirror)) := by
    change downWalkCode k hk.1 s.opp u (M.map mirror) (U.map mirror) = _
    unfold downWalkCode
    rw [remCode_mirror hUfree u, hinput, opp_opp]
  have hdm : ∀ (t : Side) (W : Curve), Measurable (downTransport t W) := fun t W =>
    measurable_section (f := downTransport t) (measurable_downTransport t) W
  have hsec : Prod.mk (U.map mirror) ⁻¹' (shield ⁻¹' E) =
      (fun V : Curve => shield (U.map mirror, V)) ⁻¹' E := rfl
  have hE1 : MeasurableSet (Prod.mk (U.map mirror) ⁻¹' (shield ⁻¹' E)) :=
    measurable_prodMk_left (hshield hE)
  have hE2 : MeasurableSet (Prod.mk U ⁻¹' (shield ⁻¹' ((fun c => c.map mirror) ⁻¹' E))) :=
    measurable_prodMk_left (hshield (hmm hE))
  change κ2' (U.map mirror) (Prod.mk (U.map mirror) ⁻¹' (shield ⁻¹' E)) =
    κ2 U (Prod.mk U ⁻¹' (shield ⁻¹' ((fun c => c.map mirror) ⁻¹' E)))
  change _ = (downWalkCode k hk.1 s u M U) _
  unfold downWalkCode
  rw [hd', Measure.map_apply (hdm _ _) hE1, hup2, Measure.map_apply hmm (hdm _ _ hE1),
    Measure.map_apply (hdm _ _) hE2]
  refine measure_congr ?_
  have hVtr : ∀ᵐ V ∂upWalkCode k hk.1 s.opp (flipCode (remCode s (u, U)),
      revEx (pocketPullback s U M)), V.trace ⊆ closure half := by
    have hw := (bufferedWalks_characterization (s := s.opp) hk hflip h73 hNon.simple
      hNon.chord hNon.disj).2.2.1
    rw [upWalkCode_eq hk hflip h73 hNon.simple hNon.chord hNon.disj]
    refine ((ae_map_iff measurable_fst.aemeasurable (measurableSet_freeChord s.opp.opp)).2
      (hw.mono fun W hW => (⟨hW.1, hW.2.1, hW.2.2.1⟩ : FreeChord s.opp.opp W.1))).mono
      fun V hV => ?_
    exact hV.2.1.2.2
  filter_upwards [hVtr] with V hV
  have hr := revEx_trace hV
  have hbase : ∀ (t : Side) (W V : Curve),
      shield (W, downTransport t W V) = pocketTransport t W (revEx V) := fun t W V => by
    change ((pocketTransport t W (revEx V)).rev).rev = _
    exact rev_rev_curve _
  refine propext ?_
  change shield (U.map mirror, downTransport s.opp (U.map mirror) (V.map mirror)) ∈ E ↔
    (shield (U, downTransport s U V)).map mirror ∈ E
  rw [hbase, hbase, revEx_mirror hV, pocketTransport_mirror hUfree hr]

end IGBlueprint.Lib.N9_4Mirror
