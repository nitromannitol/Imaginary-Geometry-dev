import IGBlueprint.Lib.N24_2_StopObs
import IGBlueprint.Lib.N24_2_TraceAgreement
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred

/-! The character of the stopped field under a law paired with a disk solution. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem norm_cis_le (u : ℝ) : ‖cis u‖ ≤ 1 := by
  rw [cis, Complex.norm_exp_ofReal_mul_I]

theorem measurable_cis_apply (φ : DiskTest) : Measurable fun h : DiskField => cis (h φ) := by
  have h : Measurable fun h : DiskField => h φ := LQGMetric.measurable_distOn_apply φ
  exact Complex.continuous_exp.measurable.comp
    ((Complex.measurable_ofReal.comp h).mul_const Complex.I)

theorem stop_char {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J K : Measure DiskPair} (hj : IsProbabilityMeasure J) (hk : DiskSurvival q b C a K)
    (hl : J.map Prod.fst = K.map Prod.fst)
    [IsProbabilityMeasure (J.map pack)] [IsProbabilityMeasure (K.map pack)]
    (hp : ∀ u : ℚ, pairedAt (J.map pack) (K.map pack) (Real.toNNReal u))
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ) (φ : DiskTest) :
    ∀ᵐ x ∂J, tsupport (⇑φ) ⊆ x.1.dom (τ x.1) →
      condExp (readSigma J (atRecord a τ)) J (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a q b C (τ x.1)) φ)
          (greenCov (x.1.dom (τ x.1)) φ φ) := by
  haveI := hj
  haveI := hk.1
  have hK1 : K.map Prod.fst = radial q (b/Real.sqrt q) a := hk.2.1.1
  have hJ1 : J.map Prod.fst = radial q (b/Real.sqrt q) a := hl.trans hK1
  have hτρ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ := hJ1 ▸ hτ
  have hf : Measurable fun h : DiskField => cis (h φ) := measurable_cis_apply φ
  have hfb : ∀ h : DiskField, ‖cis (h φ)‖ ≤ 1 := fun h => norm_cis_le _
  have hcomp : IsCompact (tsupport (⇑φ)) := φ.hasCompactSupport
  obtain ⟨S, hSm, hS, hint⟩ := until_cut (μ := b/Real.sqrt q) hq ha hj hk.1 hJ1 hK1 hcomp
    hf hf hfb hfb (fun u => by
      filter_upwards [hp u] with d hd hsub
      exact hd.1 φ hsub) hτ
  set H := atRecord a τ with hH
  have hHJ : AEMeasurable H J := aemeasurable_atRecord hq ha hJ1 hτρ
  have hHK : AEMeasurable H K := aemeasurable_atRecord hq ha hK1 hτρ
  set κJ := condDistrib (Prod.snd : DiskPair → DiskField) H J with hκJ
  set κK := condDistrib (Prod.snd : DiskPair → DiskField) H K with hκK
  have hGJ : Given J H Prod.snd κJ := N21_2.given_condDistrib hHJ measurable_snd.aemeasurable
  have hGK : Given K H Prod.snd κK := N21_2.given_condDistrib hHK measurable_snd.aemeasurable
  set kJ : RMk.Rec → ℂ := fun z => ∫ h, cis (h φ) ∂κJ z with hkJ
  set kK : RMk.Rec → ℂ := fun z => ∫ h, cis (h φ) ∂κK z with hkK
  have hkJm : StronglyMeasurable kJ := hf.stronglyMeasurable.integral_kernel (κ := κJ)
  have hkKm : StronglyMeasurable kK := hf.stronglyMeasurable.integral_kernel (κ := κK)
  have hkJb : ∀ z, ‖kJ z‖ ≤ 1 := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := κJ z) (C := 1) (ae_of_all _ hfb)
    simpa using this
  have hkKb : ∀ z, ‖kK z‖ ≤ 1 := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := κK z) (C := 1) (ae_of_all _ hfb)
    simpa using this
  set ν : Measure RMk.Rec := J.map H with hν
  have hνK : K.map H = ν := by
    have hrec : AEMeasurable (fun r => r.record a (τ r)) (radial q (b/Real.sqrt q) a) := by
      have hτm : AEMeasurable τ (radial q (b/Real.sqrt q) a) := hτρ.1
      refine (N21_1Pair.aemeasurable_radial_record_rest (P := radial q (b/Real.sqrt q) a)
        (ae_radial_cont hq ha) a hτm.measurable_mk).1.congr ?_
      filter_upwards [hτm.ae_eq_mk] with r hr
      rw [← hr]
    have key : ∀ M : Measure DiskPair, M.map Prod.fst = radial q (b/Real.sqrt q) a →
        M.map H = (radial q (b/Real.sqrt q) a).map (fun r => r.record a (τ r)) := by
      intro M hM
      rw [← hM, AEMeasurable.map_map_of_aemeasurable (by rw [hM]; exact hrec)
        measurable_fst.aemeasurable]
      rfl
    rw [hν, key K hK1, key J hJ1]
  haveI : IsFiniteMeasure ν := by
    rw [hν]
    infer_instance
  have heq : ∀ B : Set RMk.Rec, MeasurableSet B →
      (∫ z in B ∩ S, kJ z ∂ν) = ∫ z in B ∩ S, kK z ∂ν := by
    intro B hB
    have hE : MeasurableSet (B ∩ S) := hB.inter hSm
    have one : ∀ (M : Measure DiskPair) [IsFiniteMeasure M] (κ : Kernel RMk.Rec DiskField)
        [IsMarkovKernel κ], AEMeasurable H M → Given M H Prod.snd κ →
        (∫ x in H ⁻¹' (B ∩ S), cis (x.2 φ) ∂M)
          = ∫ z in B ∩ S, (∫ h, cis (h φ) ∂κ z) ∂M.map H := by
      intro M _ κ _ hHM hGM
      have h1 := N21_2.integral_given_bounded (N21_2.given_restrict_record hGM hE) hf hfb
      have hm : StronglyMeasurable fun z => ∫ h, cis (h φ) ∂κ z :=
        hf.stronglyMeasurable.integral_kernel (κ := κ)
      rw [h1, setIntegral_map hE hm.aestronglyMeasurable hHM]
    have eJ := one J κJ hHJ hGJ
    have eK := one K κK hHK hGK
    rw [hνK] at eK
    rw [← eJ, ← eK]
    exact hint B hB
  have hkk : ∀ᵐ z ∂ν, z ∈ S → kJ z = kK z := by
    rw [← ae_restrict_iff' hSm]
    have hiJ : Integrable kJ (ν.restrict S) :=
      Integrable.of_bound hkJm.aestronglyMeasurable 1 (ae_of_all _ hkJb)
    have hiK : Integrable kK (ν.restrict S) :=
      Integrable.of_bound hkKm.aestronglyMeasurable 1 (ae_of_all _ hkKb)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hiJ hiK fun B hB _ => ?_
    rw [Measure.restrict_restrict hB]
    exact heq B hB
  -- the frozen stopped test of the solution `K`
  have hτK : RecordStop (K.map Prod.fst) Radial.past τ := hK1 ▸ hτρ
  have htest := (hk.2.2.2 τ hτK).2 φ
  have hCK : condExp (readSigma K H) K (fun y => cis (y.2 φ)) =ᵐ[K] fun x => kK (H x) :=
    N22_1.condExp_readSigma_given_ae hGK hf hfb
  have hCJ : condExp (readSigma J H) J (fun y => cis (y.2 φ)) =ᵐ[J] fun x => kJ (H x) :=
    N22_1.condExp_readSigma_given_ae hGJ hf hfb
  set p : Radial → Prop := fun r => tsupport (⇑φ) ⊆ r.dom (τ r) →
    kK (r.record a (τ r)) = charGaussian (against (r.survivorMean a q b C (τ r)) φ)
      (greenCov (r.dom (τ r)) φ φ) with hpdef
  have hpK : ∀ᵐ x ∂K, p x.1 := by
    filter_upwards [htest, hCK] with x h1 h2 hsub
    exact h2.symm.trans (h1 hsub)
  have hpK' : ∀ᵐ y ∂K.map pack, p (decodeRadial y.1) := by
    have hN : K {x : DiskPair | ¬ p x.1} = 0 := ae_iff.1 hpK
    obtain ⟨T, hsub, hTm, hT0⟩ := exists_measurable_superset_of_null hN
    have h0 : (K.map pack) (unpack ⁻¹' T) = 0 := by
      rw [Measure.map_apply measurable_pack (measurable_unpack hTm)]
      rw [← hT0]
      refine measure_congr ?_
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [ae_unpack_pack hq ha hK1] with x hx
      rw [mem_preimage, mem_preimage, hx]
    have h1 : ∀ᵐ y ∂K.map pack, unpack y ∉ T := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [h1] with y hy
    by_contra h
    exact hy (hsub h)
  have hcode : ∀ᵐ c ∂(K.map pack).map Prod.fst, p (decodeRadial c) :=
    N21_2.ae_map_pred_standard measurable_fst (p := fun c => p (decodeRadial c)) hpK'
  have hlaw : (K.map pack).map Prod.fst = (J.map pack).map Prod.fst := by
    have key : ∀ M : Measure DiskPair,
        (M.map pack).map Prod.fst = (M.map Prod.fst).map encodeRadial := by
      intro M
      rw [Measure.map_map measurable_fst measurable_pack,
        Measure.map_map measurable_encodeRadial measurable_fst]
      rfl
    rw [key, key, hl]
  rw [hlaw] at hcode
  have hpJ : ∀ᵐ x ∂J, p x.1 := by
    have h1 : ∀ᵐ y ∂J.map pack, p (decodeRadial y.1) :=
      ae_of_ae_map measurable_fst.aemeasurable hcode
    have h2 := ae_of_ae_map measurable_pack.aemeasurable h1
    filter_upwards [h2, ae_unpack_pack hq ha hJ1] with x h3 h4
    have e : decodeRadial (pack x).1 = x.1 := congrArg Prod.fst h4
    rwa [e] at h3
  have hSJ : ∀ᵐ x ∂J, H x ∈ S ↔ tsupport (⇑φ) ⊆ x.1.dom (τ x.1) :=
    ae_of_ae_map (μ := J) measurable_fst.aemeasurable
      (p := fun r => r.record a (τ r) ∈ S ↔ tsupport (⇑φ) ⊆ r.dom (τ r)) hS
  filter_upwards [hCJ, ae_of_ae_map hHJ hkk, hpJ, hSJ] with x h1 h2 h3 h4 hsub
  exact h1.trans ((h2 (h4.2 hsub)).trans (h3 hsub))

end IGBlueprint.Lib.N24_2
