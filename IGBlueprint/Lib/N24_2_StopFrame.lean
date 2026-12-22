import IGBlueprint.Lib.N24_2_StopObs
import IGBlueprint.Lib.N24_2_TraceAgreement
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N25_6ProjectionMeasure

/-! The frame character of the stopped field on stopped record events. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem osc_neg {n : ℕ} (v : Fin n → DiskTest) (u : Fin n → ℝ) (h : DiskField) :
    osc v (fun i => -u i) h = -osc v u h := by
  simp only [osc, neg_mul, Finset.sum_neg_distrib]

theorem stop_frame {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J K : Measure DiskPair} (hj : IsProbabilityMeasure J) (hk : DiskSurvival q b C a K)
    (hl : J.map Prod.fst = K.map Prod.fst)
    [IsProbabilityMeasure (J.map pack)] [IsProbabilityMeasure (K.map pack)]
    (hp : ∀ u : ℚ, pairedAt (J.map pack) (K.map pack) (Real.toNNReal u))
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ)
    {n : ℕ} (v : Fin n → DiskTest) (hv : OrthonormalTests v) (u : Fin n → ℝ) :
    ∃ S : Set DiskPair, MeasurableSet[readSigma J (atRecord a τ)] S ∧
      (∀ᵐ x ∂J, x ∈ S ↔ ∀ i, tsupport (⇑(v i)) ⊆ x.1.dom (τ x.1)) ∧
      ∀ B : Set DiskPair, MeasurableSet[readSigma J (atRecord a τ)] B →
      ∀ T : Set DiskField, MeasurableSet T →
        (∫ x in (B ∩ S) ∩ (remainder v (a.harmonic q C) ∘ Prod.snd) ⁻¹' T, cis (osc v u x.2) ∂J) =
          charGaussian 0 (∑ i, (u i)^2) *
            (J.real ((B ∩ S) ∩ (remainder v (a.harmonic q C) ∘ Prod.snd) ⁻¹' T)) := by
  haveI := hj
  haveI := hk.1
  have hK1 : K.map Prod.fst = radial q (b/Real.sqrt q) a := hk.2.1.1
  have hJ1 : J.map Prod.fst = radial q (b/Real.sqrt q) a := hl.trans hK1
  have hτρ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ := hJ1 ▸ hτ
  set A : Set ℂ := ⋃ i, tsupport (⇑(v i)) with hA
  have hAc : IsCompact A := isCompact_iUnion fun i => (v i).hasCompactSupport
  obtain ⟨S0, hS0m, hS0⟩ := stop_support (μ := b/Real.sqrt q) hq ha hτρ hAc
  set H := atRecord a τ with hH
  have hHJ : AEMeasurable H J := aemeasurable_atRecord hq ha hJ1 hτρ
  set G : DiskPair → RMk.Rec := hHJ.mk H with hG
  have hGm : Measurable G := hHJ.measurable_mk
  have hGH : ∀ᵐ x ∂J, H x = G x := hHJ.ae_eq_mk
  have hS0J : ∀ᵐ x ∂J, H x ∈ S0 ↔ A ⊆ x.1.dom (τ x.1) :=
    ae_of_ae_map (μ := J) measurable_fst.aemeasurable
      (p := fun r => r.record a (τ r) ∈ S0 ↔ A ⊆ r.dom (τ r)) (by rw [hJ1]; exact hS0)
  set S : Set DiskPair := G ⁻¹' S0 with hS
  have hSmem : ∀ᵐ x ∂J, x ∈ S ↔ A ⊆ x.1.dom (τ x.1) := by
    filter_upwards [hS0J, hGH] with x h1 h2
    change G x ∈ S0 ↔ _
    rw [← h2]
    exact h1
  have hSread : MeasurableSet[readSigma J H] S := by
    refine MeasurableSpace.measurableSet_generateFrom ⟨hGm hS0m, H ⁻¹' S0, ⟨S0, hS0m, rfl⟩, ?_⟩
    filter_upwards [hGH] with x hx
    change G x ∈ S0 ↔ H x ∈ S0
    rw [hx]
  refine ⟨S, hSread, ?_, fun B hB T hT => ?_⟩
  · filter_upwards [hSmem] with x hx
    rw [hx, hA, iUnion_subset_iff]
  have hBm : MeasurableSet B :=
    (MeasurableSpace.generateFrom_le fun _ h => h.1 : readSigma J H ≤ _) B hB
  obtain ⟨B', ⟨B0, hB0, hB'⟩, hBB'⟩ := N21_3.known_of_readSigma J H hB
  set c : ℝ := Real.exp (-(∑ i, (u i)^2)/2) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c ≤ 1 := by
    rw [hc, Real.exp_le_one_iff]
    have : 0 ≤ ∑ i, (u i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hcg : charGaussian 0 (∑ i, (u i)^2) = (c : ℂ) := by
    rw [hc, charGaussian, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hR : Measurable (remainder v (a.harmonic q C)) := by
    cases n with
    | zero =>
      have h : remainder v (a.harmonic q C) = id := by
        funext h
        unfold remainder
        simp
      rw [h]
      exact measurable_id
    | succ m => exact (frame_read v u (v 0) a q C).2.1
  have key : ∀ u' : Fin n → ℝ, (∑ i, (u' i)^2) = (∑ i, (u i)^2) → ∀ ψ : DiskTest,
      (∫ x in B ∩ S, cis (osc v u' x.2) * cis (remEval v ψ x.2) ∂J)
        = (c : ℂ) * ∫ x in B ∩ S, cis (remEval v ψ x.2) ∂J := by
    intro u' hu' ψ
    set f : DiskField → ℂ := fun h => cis (osc v u' h) * cis (remEval v ψ h) with hfdef
    set g : DiskField → ℂ := fun h => (c : ℂ) * cis (remEval v ψ h) with hgdef
    have hcis : Measurable cis :=
      Complex.continuous_exp.measurable.comp (Complex.measurable_ofReal.mul_const Complex.I)
    have hf : Measurable f :=
      (hcis.comp (measurable_osc v u')).mul (hcis.comp (measurable_remEval v ψ))
    have hg : Measurable g := (hcis.comp (measurable_remEval v ψ)).const_mul _
    have hcis1 : ∀ t : ℝ, ‖cis t‖ = 1 := fun t => by
      rw [cis, Complex.norm_exp_ofReal_mul_I]
    have bf : ∀ h, ‖f h‖ ≤ 1 := fun h => by
      simp only [hfdef, norm_mul, hcis1, mul_one, le_refl]
    have bg : ∀ h, ‖g h‖ ≤ 1 := fun h => by
      simp only [hgdef, norm_mul, hcis1, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0]
      exact hc1
    obtain ⟨S1, hS1m, hS1, hint⟩ := until_cut (μ := b/Real.sqrt q) hq ha hj hj hJ1 hJ1 hAc
      hf hg bf bg (fun w => by
        filter_upwards [hp w] with d hd hsub
        have hsp := hd.2 n v hv (fun i => (subset_iUnion (fun i => tsupport (⇑(v i))) i).trans hsub)
          u' ψ
        unfold splitPhase at hsp
        rw [hu', hcg] at hsp
        simp only [hfdef, hgdef]
        rw [integral_const_mul]
        exact hsp) hτ
    have hS1J : ∀ᵐ x ∂J, H x ∈ S1 ↔ A ⊆ x.1.dom (τ x.1) :=
      ae_of_ae_map (μ := J) measurable_fst.aemeasurable
        (p := fun r => r.record a (τ r) ∈ S1 ↔ A ⊆ r.dom (τ r)) hS1
    have hset : (H ⁻¹' (B0 ∩ S1) : Set DiskPair) =ᵐ[J] (B ∩ S : Set DiskPair) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hS1J, hSmem, hBB'] with x h1 h2 h3
      rw [mem_preimage, mem_inter_iff, mem_inter_iff, h1, h2, h3, ← hB']
      rfl
    have h := hint B0 hB0
    rw [← hH, Measure.restrict_congr_set hset] at h
    simp only [hfdef, hgdef] at h
    rw [h, integral_const_mul]
  have hθ : Measurable fun x : DiskPair => osc v u x.2 := (measurable_osc v u).comp measurable_snd
  have hRs : Measurable fun x : DiskPair => remainder v (a.harmonic q C) x.2 :=
    hR.comp measurable_snd
  have hrem : ∀ (h : DiskField) (ψ : DiskTest),
      remainder v (a.harmonic q C) h ψ = remEval v ψ h := fun h ψ =>
    (frame_read v u ψ a q C).2.2.2 h
  have hmain := N25_6.ProjectionMeasure.setIntegral_cis_eq (W := dWin) (μ := J.restrict (B ∩ S))
    hRs hθ hc0 (fun p => by
      have h := key u rfl (N25_6.ProjectionMeasure.ratTest p)
      simp only [hrem]
      simpa only [cis, mul_comm Complex.I] using h)
    (fun p => by
      have h := key (fun i => -u i) (by simp only [neg_sq]) (N25_6.ProjectionMeasure.ratTest p)
      simp only [osc_neg] at h
      simp only [hrem]
      simpa only [cis, mul_comm Complex.I] using h) hT
  have hpre : MeasurableSet ((fun x : DiskPair => remainder v (a.harmonic q C) x.2) ⁻¹' T) :=
    hRs hT
  rw [Measure.restrict_restrict hpre, measureReal_restrict_apply hpre, inter_comm] at hmain
  rw [hcg]
  exact hmain

end IGBlueprint.Lib.N24_2
