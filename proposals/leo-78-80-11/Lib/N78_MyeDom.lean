import IGBlueprint.Lib.N78_MyeInt
import IGBlueprint.Lib.N78_MhgFin
import IGBlueprint.Lib.N78_MtoFin
import IGBlueprint.Lib.N78_MxkEnd

/-!
# Node 78.1, the means: measures which dominate the success laws

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansFlow.lean`), text and names unchanged, in the name space of this prefix. (l. 1892 to 2153). The open leaves are read from `Leaves`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

variable (H : Leaves) (p : PairParameters) (P : Measure DirectedPair)

/-- The flow law can be chosen measurably in the cut and the held crossing (analytic graph, one value). -/
theorem flowPart_kernel (hp : p.good) (second : Bool) (τ : Measure (AnnularCut × Curve)) [SFinite τ] :
    ∃ K : Kernel (AnnularCut × Curve) Curve, IsMarkovKernel K ∧ ∀ᵐ w ∂τ, w.1.marked →
      HeldPath w.1 w.2 second → (∃ ν : Measure Curve, IsProbabilityMeasure ν ∧ FlowPart w.1 p w.2 second ν) →
        FlowPart w.1 p w.2 second (K w) := by
  classical
  have := cut_standardQ
  obtain ⟨T, hT, hTG⟩ := flowGraph_analytic p hp second
  set G : AnnularCut × Curve → ProbabilityMeasure Curve → Prop := fun w ν =>
    w.1.marked ∧ HeldPath w.1 w.2 second ∧ FlowPart w.1 p w.2 second (ν : Measure Curve) with hG
  have an : ∀ U : Set (ProbabilityMeasure Curve), MeasurableSet U →
      NullMeasurableSet {w | ∃ ν ∈ U, G w ν} τ := by
    intro U hU
    obtain ⟨tW, hbW, hpW⟩ := (inferInstance : StandardBorelSpace (AnnularCut × Curve)).polish
    obtain ⟨tM, hbM, hpM⟩ := (inferInstance : StandardBorelSpace (ProbabilityMeasure Curve)).polish
    have h : {w | ∃ ν ∈ U, G w ν} = (fun x => x.1.1) '' (T ∩ (fun x => x.1.2) ⁻¹' U) := by
      ext w
      constructor
      · rintro ⟨ν, hν, h⟩
        obtain ⟨r, hr⟩ := (hTG w ν).2 h
        exact ⟨((w, ν), r), ⟨hr, hν⟩, rfl⟩
      · rintro ⟨⟨⟨w', ν⟩, r⟩, ⟨hr, hν⟩, rfl⟩
        exact ⟨ν, hν, (hTG w' ν).1 ⟨r, hr⟩⟩
    rw [h]
    have hm : MeasurableSet (T ∩ (fun x => x.1.2) ⁻¹' U) := hT.inter ((measurable_snd.comp measurable_fst) hU)
    exact InteractingSLE.analyticSet_nullMeasurableSet_of_sFinite
      (hm.analyticSet.image_of_continuous (continuous_fst.comp continuous_fst)) τ
  have hE : NullMeasurableSet {w | ∃ ν, G w ν} τ := by
    simpa using an univ MeasurableSet.univ
  set ν0 : ProbabilityMeasure Curve := ⟨Measure.dirac (Curve.const pole), inferInstance⟩
  set f : AnnularCut × Curve → ProbabilityMeasure Curve := fun w =>
    if h : ∃ ν, G w ν then h.choose else ν0 with hfd
  have hf : NullMeasurable f τ := by
    intro U hU
    have h : f ⁻¹' U = {w | ∃ ν ∈ U, G w ν} ∪ ({w | ∃ ν, G w ν}ᶜ ∩ {_w | ν0 ∈ U}) := by
      ext w
      by_cases h : ∃ ν, G w ν
      · have hc := h.choose_spec
        have huni : ∀ ν, G w ν → ν = h.choose := fun ν hν =>
          Subtype.ext (flowPart_unique p hp w.1 hν.1 w.2 second hν.2.1 ν h.choose hν.2.2 hc.2.2)
        have hfw : f w = h.choose := dif_pos h
        constructor
        · intro hw
          rw [mem_preimage, hfw] at hw
          exact Or.inl ⟨_, hw, hc⟩
        · rintro (⟨ν, hν, hGν⟩ | ⟨hn, -⟩)
          · rw [mem_preimage, hfw, ← huni ν hGν]
            exact hν
          · exact absurd h hn
      · have hfw : f w = ν0 := dif_neg h
        constructor
        · intro hw
          rw [mem_preimage, hfw] at hw
          exact Or.inr ⟨h, hw⟩
        · rintro (⟨ν, -, hGν⟩ | ⟨-, hw⟩)
          · exact absurd ⟨ν, hGν⟩ h
          · rw [mem_preimage, hfw]
            exact hw
    rw [h]
    exact (an U hU).union (hE.compl.inter (MeasurableSet.const _).nullMeasurableSet)
  have hfa : AEMeasurable f τ := hf.aemeasurable
  obtain ⟨g, hg, hfg⟩ := hfa
  have hgm : Measurable fun w => (g w : Measure Curve) := measurable_subtype_coe.comp hg
  refine ⟨⟨fun w => (g w : Measure Curve), hgm⟩, ⟨fun w => (g w).2⟩, ?_⟩
  filter_upwards [hfg] with w hw hm hA hex
  have h : ∃ ν, G w ν := by
    obtain ⟨ν, hν, hF⟩ := hex
    exact ⟨⟨ν, hν⟩, hm, hA, hF⟩
  show FlowPart w.1 p w.2 second (g w : Measure Curve)
  rw [← hw, show f w = h.choose from dif_pos h]
  exact h.choose_spec.2.2

include H in
/-- Measures which dominate the success laws, concentrated on good data. The success outcomes of all sources and
all moduli are among countably many forms (the experiment, the cut level). -/
theorem means_dom (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (M : Bool → Measure Held) (MP : Measure (AnnularCut × DirectedPair)),
      (∀ j, SFinite (M j)) ∧ SFinite MP ∧
      (∀ j, ∀ᵐ z ∂M j, z.1 = z.2.1.outer ∧ z.2.1.marked ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves ∧
        HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
        z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
        LocallyIntegrable (heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j))) ∧
      (∀ᵐ w ∂MP, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (onSuccess (S.R δ u D)).map (heldOf j) ≪ M j ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            (∀ N : Set Held, M j N = 0 → ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∉ N) ∧
            (∀ N : Set (AnnularCut × DirectedPair), MP N = 0 → ∀ᵐ z ∂ρ,
              0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
                ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∉ N) ∧
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → heldCross z.1 j z.2.1 = z.2.2 := by
  obtain ⟨R, hR, hdom⟩ := success_dom p P hp hP u hu δ hm ht
  have hfin : ∀ n, IsFiniteMeasure (R n) := by
    intro n
    rcases hR n with h | ⟨J, -, e, S, D, -, h⟩
    · rw [h]
      infer_instance
    · rw [h]
      unfold onSuccess Source.R
      infer_instance
  have hw : ∀ j : Bool, Measurable fun x : OuterTrial => (x.data, pr x.crossing j) := fun j =>
    measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_crossing)
  set τ : Bool → Measure (AnnularCut × Curve) := fun j =>
    (Measure.sum R).map fun x => (x.data, pr x.crossing j) with hτ
  have hτs : ∀ j, SFinite (τ j) := fun j => by rw [hτ]; infer_instance
  have hK := fun j => flowPart_kernel p hp (!j) (τ j)
  choose K hKm hKF using hK
  have hf : ∀ j : Bool, Measurable fun a : (AnnularCut × Curve) × Curve => (a.1.1, pairAt j a.1.2 a.2) := by
    intro j
    refine (measurable_fst.comp measurable_fst).prodMk ?_
    cases j
    · exact (measurable_snd.comp measurable_fst).prodMk measurable_snd
    · exact measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  set μ0 : Bool → Measure (AnnularCut × DirectedPair) := fun j =>
    (τ j ⊗ₘ K j).map fun a => (a.1.1, pairAt j a.1.2 a.2) with hμ0
  have hμ0s : ∀ j, SFinite (μ0 j) := fun j => by
    have := hτs j
    have := hKm j
    rw [hμ0]
    infer_instance
  set G0 : Set (AnnularCut × DirectedPair) := {w | w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧
    pole ∉ w.2.2.trace} with hG0
  have hG0n : NullMeasurableSet G0 (μ0 false + μ0 true) := by
    have := hμ0s false
    have := hμ0s true
    exact H.goodPairs _
  obtain ⟨GP, hGP, hGPm, hGPe⟩ := hG0n.exists_measurable_subset_ae_eq
  set μ : Bool → Measure (AnnularCut × DirectedPair) := fun j => (μ0 j).restrict GP with hμ
  have hμs : ∀ j, SFinite (μ j) := fun j => by
    have := hμ0s j
    rw [hμ]
    infer_instance
  have hfacts : ∀ n (j : Bool), ∀ᵐ z ∂(R n).map (heldOf j), z.1 = z.2.1.outer ∧ z.2.1.marked ∧
      z.2.1.stubMark ∧ z.2.2 ∈ properCurves ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
      z.2.2.trace ∩ z.2.1.region = inRegion z.2.1 (heldCross z.2.1 j z.2.2) ∩ z.2.1.region ∧
      LocallyIntegrable (heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j)) := by
    intro n j
    rcases hR n with h | ⟨J, hJ, e, S, D, hae, h⟩
    · rw [h, Measure.map_zero]
      simp
    · rw [h]
      exact held_success H p P hp hP u hu δ hm ht J hJ e S D hae j
  refine ⟨fun j => (Measure.sum R).map (heldOf j), μ false + μ true, fun j => inferInstance, ?_, ?_, ?_, ?_⟩
  · have := hμs false
    have := hμs true
    infer_instance
  · intro j
    dsimp only
    rw [Measure.map_sum (measurable_heldOf j).aemeasurable, Measure.ae_sum_iff]
    exact fun n => hfacts n j
  · have h : ∀ j, ∀ᵐ w ∂μ j, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace :=
      fun j => (ae_restrict_mem hGPm).mono fun w hw => hGP hw
    rw [ae_add_measure_iff]
    exact ⟨h false, h true⟩
  intro J hJ e S D hae j
  have hsucc := hdom J hJ e S D hae
  refine ⟨hsucc.map (measurable_heldOf j), fun ρ κ hML => ?_⟩
  set g : Seen → ℝ≥0∞ := fun z => κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) with hg
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hgm : AEMeasurable g ρ := by
    have h := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hML.2.2.1
    refine (h.comp_measurable hproj).congr (Eventually.of_forall fun z => ?_)
    simp [hg, Function.comp]
  have hseen : (onSuccess (S.R δ u D)).map (seenOf j) = ρ.withDensity g := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply (measurable_seenOf j) hA, withDensity_apply _ hA, onSuccess,
      Measure.restrict_apply ((measurable_seenOf j) hA)]
    have h := hML.2.2.2.1 A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h
    exact h
  have down : ∀ Q : Seen → Prop, (∀ᵐ z ∂(onSuccess (S.R δ u D)).map (seenOf j), Q z) →
      ∀ᵐ z ∂ρ, g z ≠ 0 → Q z := fun Q hQ => (ae_withDensity_iff' hgm).1 (hseen ▸ hQ)
  have hQ := down _ (H.seen p P hp hP u hu δ hm ht J hJ e S D hae j)
  have hflow := ae_of_ae_map hproj.aemeasurable hML.2.2.2.2
  have hker : ∀ᵐ z ∂ρ, g z ≠ 0 → FlowAt p (!j) (K j) (z.1, z.2.2) := by
    refine down _ ?_
    refine ae_of_ae_map (f := fun z : Seen => (z.1, z.2.2)) hproj.aemeasurable ?_
    rw [Measure.map_map hproj (measurable_seenOf j)]
    exact ((hsucc.map (hw j)).ae_le (hKF j))
  have huniq : ∀ᵐ z ∂ρ, g z ≠ 0 → K j (z.1, z.2.2) = κ (z.1, z.2.2) := by
    filter_upwards [hQ, hflow, hker] with z h1 h2 h3 hz
    obtain ⟨hI, hA, -⟩ := h1 hz
    have hF : FlowPart z.1 p z.2.2 (!j) (κ (z.1, z.2.2)) := h2 (pos_iff_ne_zero.2 hz)
    have hprob := hML.2.1 (z.1, z.2.2)
    have hKF' := h3 hz hI hA ⟨_, hprob, hF⟩
    have := hKm j
    exact flowPart_unique p hp z.1 hI z.2.2 (!j) hA _ _ hKF' hF
  refine ⟨fun N hN => ?_, fun N hN => ?_, ?_⟩
  · have hN' := measure_toMeasurable (μ := (Measure.sum R).map (heldOf j)) N
    rw [hN] at hN'
    have h1 : ∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j),
        y ∉ toMeasurable ((Measure.sum R).map (heldOf j)) N :=
      (hsucc.map (measurable_heldOf j)).ae_le (measure_eq_zero_iff_ae_notMem.1 hN')
    have h2 := ae_of_ae_map (measurable_heldOf j).aemeasurable h1
    have h3 := ae_of_ae_map (measurable_heldOf j).aemeasurable
      (held_success H p P hp hP u hu δ hm ht J hJ e S D hae j)
    have h4 : ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (seenOf j),
        (z.1.outer, z.1, z.2.1) ∉ toMeasurable ((Measure.sum R).map (heldOf j)) N := by
      have hm' : Measurable fun z : Seen => (z.1.outer, z.1, z.2.1) :=
        (measurable_outer.comp measurable_fst).prodMk
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      rw [ae_map_iff (measurable_seenOf j).aemeasurable]
      swap
      · exact (hm' (measurableSet_toMeasurable _ _)).compl
      filter_upwards [h2, h3] with x hx hx3
      have e1 : heldOf j x = (x.data.outer, x.data, pr x.full j) := by
        have : x.observation = x.data.outer := hx3.1
        show (x.observation, x.data, pr x.full j) = _
        rw [this]
      rw [e1] at hx
      exact hx
    filter_upwards [down _ h4] with z hz hpos h
    exact hz (pos_iff_ne_zero.1 hpos) (subset_toMeasurable _ _ h)
  · have trans : ∀ N' : Set (AnnularCut × DirectedPair), MeasurableSet N' → μ0 j N' = 0 →
        ∀ᵐ z ∂ρ, g z ≠ 0 → ∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∉ N' := by
      intro N' hN'm hN'
      rw [hμ0] at hN'
      rw [Measure.map_apply (hf j) hN'm] at hN'
      have := hτs j
      have := hKm j
      rw [Measure.compProd_apply ((hf j) hN'm),
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left ((hf j) hN'm))] at hN'
      have h1 : ∀ᵐ z ∂ρ, g z ≠ 0 → K j (z.1, z.2.2)
          (Prod.mk (z.1, z.2.2) ⁻¹' ((fun a => (a.1.1, pairAt j a.1.2 a.2)) ⁻¹' N')) = 0 := by
        refine down _ ?_
        refine ae_of_ae_map (f := fun z : Seen => (z.1, z.2.2)) (p := fun w => K j w
          (Prod.mk w ⁻¹' ((fun a => (a.1.1, pairAt j a.1.2 a.2)) ⁻¹' N')) = 0) hproj.aemeasurable ?_
        rw [Measure.map_map hproj (measurable_seenOf j)]
        exact (hsucc.map (hw j)).ae_le hN'
      filter_upwards [h1, huniq] with z h1 h2 hz
      have h4 := h1 hz
      rw [h2 hz] at h4
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with B hB
      exact hB
    have hNj : μ j N = 0 := by
      cases j
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_right le_rfl _) hN.le))
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_left le_rfl _) hN.le))
    set N' := toMeasurable (μ j) N with hN'd
    have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
    have hN' : μ0 j (N' ∩ GP) = 0 := by
      rw [← Measure.restrict_apply hN'm]
      show μ j N' = 0
      rw [hN'd, measure_toMeasurable, hNj]
    set Bad := toMeasurable (μ0 false + μ0 true) (G0 \ GP) with hBadd
    have hBad : μ0 j Bad = 0 := by
      have h : (μ0 false + μ0 true) Bad = 0 := by
        rw [hBadd, measure_toMeasurable]
        exact (ae_eq_set.1 hGPe).2
      cases j
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_right le_rfl _) h.le))
      · exact (le_zero_iff.1 (le_trans (Measure.le_add_left le_rfl _) h.le))
    filter_upwards [trans _ (hN'm.inter hGPm) hN', trans _ (measurableSet_toMeasurable _ _) hBad,
      H.success p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z h1 h2 h3 hpos
    have hz : g z ≠ 0 := pos_iff_ne_zero.1 hpos
    filter_upwards [h1 hz, h2 hz, h3 hpos] with B hB1 hB2 hB3 h
    have hBG : (z.1, pairAt j z.2.2 B) ∈ GP := by
      by_contra hc
      exact hB2 (subset_toMeasurable _ _ ⟨hB3, hc⟩)
    exact hB1 ⟨subset_toMeasurable _ _ h, hBG⟩
  · filter_upwards [hQ] with z hz hpos
    exact (hz (pos_iff_ne_zero.1 hpos)).2.2

end IGBlueprint.Lib.N78_Mye
