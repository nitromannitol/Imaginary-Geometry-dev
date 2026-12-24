import IGBlueprint.Lib.N78_MxaDif

/-!
# Node 78.1: `pair_symm` on the tests from `pair_symm` on the successes of the sample (FR78M)

`PairSymmSample`: on almost every success of the trial the two descriptions of the mean off both crossings agree. This is a statement about
the sample alone: both moving laws, `Succeeds` and everything read from it are at hand there, and no kernel appears.
`tests_of_sample`: with the joint measurability of the two descriptions it gives `PairSymmTests`.
`slices_of_null`: the converse of `N78_Mhd.null_of_slices` for a measurable set.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxa

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- **From the sample to the slices**: a measurable set whose preimage in the sample is null is null in almost every slice. -/
theorem slices_of_null {Ω Z C : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace C]
    (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → Z × C} (hφ : Measurable φ) (ρ : Measure Z) [IsFiniteMeasure ρ]
    (K : Z → Measure C) (hK : AEMeasurable K ρ) (hK1 : ∀ z, K z univ ≤ 1)
    (law : ∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B → μ (φ ⁻¹' (A ×ˢ B)) = ∫⁻ z in A, K z B ∂ρ)
    (N : Set (Z × C)) (hN : MeasurableSet N) (h : μ (φ ⁻¹' N) = 0) : ∀ᵐ z ∂ρ, K z (Prod.mk z ⁻¹' N) = 0 := by
  obtain ⟨K₀, hK₀, he⟩ : ∃ K₀ : Kernel Z C, IsFiniteKernel K₀ ∧ ∀ᵐ z ∂ρ, K z = K₀ z := by
    have hm := hK.measurable_mk
    have hs : MeasurableSet {z | hK.mk K z univ ≤ 1} := measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
    let K₀ : Kernel Z C := ⟨fun z => if hK.mk K z univ ≤ 1 then hK.mk K z else 0, Measurable.ite hs hm measurable_const⟩
    have hv : ∀ z, K₀ z = if hK.mk K z univ ≤ 1 then hK.mk K z else 0 := fun z => rfl
    refine ⟨K₀, ⟨⟨1, ENNReal.one_lt_top, fun z => ?_⟩⟩, ?_⟩
    · rw [hv]; split_ifs with h1
      · exact h1
      · simp
    · filter_upwards [hK.ae_eq_mk] with z hz
      rw [hv, ← hz, ite_eq_left (hK1 z)]
  have hlaw : μ.map φ = ρ ⊗ₘ K₀ := by
    refine Measure.ext_prod (fun {A B} hA hB => ?_)
    rw [Measure.map_apply hφ (hA.prod hB), law A B hA hB, Measure.compProd_apply_prod hA hB]
    exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun z hz => congrArg (fun m : Measure C => m B) hz))
  have h2 : (ρ ⊗ₘ K₀) N = 0 := by rw [← hlaw, Measure.map_apply hφ hN]; exact h
  rw [Measure.compProd_apply hN] at h2
  have h3 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)).1 h2
  filter_upwards [h3, he] with z h4 h5
  rw [h5]; exact h4

/-- **Open.** `pair_symm` on the sample: on almost every success the two descriptions of the mean off both crossings agree. -/
def PairSymmSample : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ),
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → ∀ᵐ x ∂(volume : Measure ℂ),
      pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x =
        pairValue p (S.trial δ u D ω).data true (S.trial δ u D ω).crossing x

/-- **`pair_symm` on the tests from the sample.** -/
theorem tests_of_sample (hsam : PairSymmSample) (hM : PairMeasurable) (hM2 : PairMeasurableSecond) : PairSymmTests := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML
  cases j
  · exact Eventually.of_forall fun z _ => Eventually.of_forall fun B _ => Eventually.of_forall fun x => rfl
  have := cut_standard
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have := seen_standard
  have hfin := hML.1
  set μ' := S.μ.restrict (won hae) with hμ'
  set c : S.Ω → AnnularCut × DirectedPair := fun ω => ((hae.mk _ ω).data, (hae.mk _ ω).crossing) with hcd
  have hc : Measurable c :=
    (measurable_trial_data.comp hae.measurable_mk).prodMk (measurable_trial_crossing.comp hae.measurable_mk)
  have hgood : ∀ᵐ w ∂μ'.map c, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace := by
    refine ae_map_of_ae _ hc (fun w => w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) ?_
    rw [ae_restrict_iff' (won_meas hae)]
    filter_upwards [hae.ae_eq_mk] with ω h1 h2
    have h3 : (S.trial δ u D ω).test = true := by rw [h1]; exact h2
    have h4 := trial_ordered h3
    have hI := (trial_facts h3 false).1
    show (hae.mk _ ω).data.marked ∧ (hae.mk _ ω).data.ordered (hae.mk _ ω).crossing ∧
      pole ∉ (hae.mk _ ω).crossing.1.trace ∧ pole ∉ (hae.mk _ ω).crossing.2.trace
    rw [← h1]
    obtain ⟨P1, P2⟩ := arms_of (X := (S.trial δ u D ω).crossing.1) (A := (S.trial δ u D ω).crossing.2) hI.2.2.2.1 h4
    exact ⟨hI, h4, P1.pole, P2.pole⟩
  have h0 := hM p hp (μ'.map c) hgood
  have h1 := hM2 p hp (μ'.map c) hgood
  have e0 := Measure.ae_ae_of_ae_prod h0.ae_eq_mk
  have e1 := Measure.ae_ae_of_ae_prod h1.ae_eq_mk
  obtain ⟨t0, hsub0, ht0m, ht00⟩ := exists_measurable_superset_of_null (ae_iff.1 e0)
  obtain ⟨t1, hsub1, ht1m, ht10⟩ := exists_measurable_superset_of_null (ae_iff.1 e1)
  set E : Set ((AnnularCut × DirectedPair) × ℂ) := {a | h0.mk _ a ≠ h1.mk _ a} with hEd
  have hE : MeasurableSet E := (measurableSet_eq_fun h0.measurable_mk h1.measurable_mk).compl
  set G : Set (AnnularCut × DirectedPair) := {w | volume (Prod.mk w ⁻¹' E) = 0} with hGd
  have hG : MeasurableSet G := (measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) hE) (measurableSet_singleton 0)
  set Bad : Set (AnnularCut × DirectedPair) := t0 ∪ t1 ∪ Gᶜ with hBd
  have hBad : MeasurableSet Bad := (ht0m.union ht1m).union hG.compl
  -- the sample avoids `Bad`
  have hsample : ∀ᵐ ω ∂μ', ∀ᵐ x ∂(volume : Measure ℂ),
      pairValue p (c ω).1 false (c ω).2 x = pairValue p (c ω).1 true (c ω).2 x := by
    rw [hμ', ae_restrict_iff' (won_meas hae)]
    filter_upwards [hsam p P hp hP u hu δ hm ht J hJ e S D hae, hae.ae_eq_mk] with ω a1 a2 a3
    have a4 : (S.trial δ u D ω).test = true := by rw [a2]; exact a3
    have a5 := a1 a4
    rw [a2] at a5
    exact a5
  have hbad : μ' (c ⁻¹' Bad) = 0 := by
    have b0 : μ' (c ⁻¹' t0) = 0 := by rw [← Measure.map_apply hc ht0m]; exact ht00
    have b1 : μ' (c ⁻¹' t1) = 0 := by rw [← Measure.map_apply hc ht1m]; exact ht10
    have b2 : μ' {ω | ¬ ∀ᵐ x ∂(volume : Measure ℂ),
        pairValue p (c ω).1 false (c ω).2 x = pairValue p (c ω).1 true (c ω).2 x} = 0 := ae_iff.1 hsample
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null (measure_union_null b0 b1) b2)
    by_contra hn
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨⟨n0, n1⟩, n2⟩ := hn
    have w0 : ∀ᵐ x ∂(volume : Measure ℂ), pairValue p (c ω).1 false (c ω).2 x = h0.mk _ (c ω, x) := by
      by_contra hx; exact n0 (hsub0 hx)
    have w1 : ∀ᵐ x ∂(volume : Measure ℂ), pairValue p (c ω).1 true (c ω).2 x = h1.mk _ (c ω, x) := by
      by_contra hx; exact n1 (hsub1 hx)
    rcases hω with (hω | hω) | hω
    · exact n0 hω
    · exact n1 hω
    · refine hω ?_
      show volume (Prod.mk (c ω) ⁻¹' E) = 0
      have w2 : ∀ᵐ x ∂(volume : Measure ℂ), h0.mk _ (c ω, x) = h1.mk _ (c ω, x) := by
        filter_upwards [w0, w1, n2] with x a b d
        exact a.symm.trans (d.trans b)
      exact ae_iff.1 w2
  -- to the held side and the moving crossing
  set ψ : Seen × Curve → AnnularCut × DirectedPair := fun a => (a.1.1, pairAt true a.1.2.2 a.2) with hψd
  have hψ : Measurable ψ :=
    measurable_fst.fst.prodMk ((measurable_pairAt true).comp (measurable_fst.snd.snd.prodMk measurable_snd))
  have hcψ : ∀ ω, ψ (shown hae true ω) = c ω := fun ω => by
    show ((hae.mk _ ω).data, pairAt true (pr (hae.mk _ ω).crossing true) (pr (hae.mk _ ω).crossing (!true))) = _
    rw [pairAt_pr]
  have hN'm : MeasurableSet (ψ ⁻¹' Bad) := hψ hBad
  have hN0 : μ' (shown hae true ⁻¹' (ψ ⁻¹' Bad)) = 0 := by
    have : shown hae true ⁻¹' (ψ ⁻¹' Bad) = c ⁻¹' Bad := Set.ext fun ω => by
      show ψ (shown hae true ω) ∈ Bad ↔ c ω ∈ Bad
      rw [hcψ]
    rw [this]; exact hbad
  have hsl := slices_of_null μ' (shown_meas hae true) ρ (tested κ true) (tested_meas hML) (tested_le hML) (law_rect hae hML)
    (ψ ⁻¹' Bad) hN'm hN0
  filter_upwards [hsl] with z hz hpos
  have hz' : κ (z.1, z.2.2) (Prod.mk z ⁻¹' (ψ ⁻¹' Bad) ∩ Tests z.1 z.2.2 (!true)) = 0 := by
    have h5 := hz
    unfold tested at h5
    rwa [Measure.restrict_apply (measurable_prodMk_left hN'm)] at h5
  have h6 : ∀ᵐ B ∂κ (z.1, z.2.2), B ∉ Prod.mk z ⁻¹' (ψ ⁻¹' Bad) ∩ Tests z.1 z.2.2 (!true) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hz'
  filter_upwards [h6] with B hB hBT
  have hw : ψ (z, B) ∉ Bad := fun hb => hB ⟨hb, hBT⟩
  simp only [hBd, mem_union, not_or] at hw
  obtain ⟨⟨n0, n1⟩, n2⟩ := hw
  have w0 : ∀ᵐ x ∂(volume : Measure ℂ), pairValue p (ψ (z, B)).1 false (ψ (z, B)).2 x = h0.mk _ (ψ (z, B), x) := by
    by_contra hx; exact n0 (hsub0 hx)
  have w1 : ∀ᵐ x ∂(volume : Measure ℂ), pairValue p (ψ (z, B)).1 true (ψ (z, B)).2 x = h1.mk _ (ψ (z, B), x) := by
    by_contra hx; exact n1 (hsub1 hx)
  have w2 : ∀ᵐ x ∂(volume : Measure ℂ), h0.mk _ (ψ (z, B), x) = h1.mk _ (ψ (z, B), x) := by
    rw [ae_iff]
    exact not_not.1 n2
  filter_upwards [w0, w1, w2] with x a b d
  exact a.trans (d.trans b.symm)

end IGBlueprint.Lib.N78_Mxa
