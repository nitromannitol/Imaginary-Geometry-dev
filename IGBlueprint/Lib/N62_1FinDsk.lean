import IGBlueprint.Lib.N62_1FinDkm
import IGBlueprint.Lib.N49_3FinDefs
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N4_1FieldCov
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N33_1FinIChr

/-!
# Node 62.1: the law of the field seen from an interior target

`law_pull`: a free field law on the half-plane, read in a conformal chart from the disk, is a free field law on the disk. `diskLaw`: with
`mean_disk` this is the law of the disk field of an interior target (their `N35_3.diskField35`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_1Fin.Dk

open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A field with the characters of a free field has the free field law. -/
theorem map_eq_of_gff {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld U} (hG : GFF P h m) : P.map h = gffLaw U m := by
  have h1 := N25_2.gff_gffLaw hU hm
  have hP := hG.1
  have := N25_2.isProbabilityMeasure_gffLaw hU hm
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hG.2.1.aemeasurable).2 inferInstance
  refine N21_2Fin.finite_law_fld fun φ => ?_
  rw [integral_map hG.2.1.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable,
    N26_1Fin.gff_char hU hG φ]
  exact (N26_1Fin.gff_char hU h1 φ).symm

/-- **Conformal transport of a free field law.** -/
theorem law_pull {U V : Window} (hU : ZBAdmissible U) (hV : ZBAdmissible V) {f : ℂ → ℂ} {m g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (himg : f '' points V = points U)
    (hm : ContinuousOn m (points U)) (hg : ContinuousOn g (points V)) :
    HasLawOn (gffLaw U m) (pullAdd V f g) (gffLaw V fun z => m (f z) + g z) := by
  have hU' : MapsTo f (points V) (points U) := mapsTo_iff_image_subset.2 himg.le
  have hml : LocallyIntegrableOn m (points U) := hm.locallyIntegrableOn U.isOpen.measurableSet
  have hc : ContinuousOn (fun z => m (f z) + g z) (points V) := (hm.comp hd.continuousOn hU').add hg
  have hcl : LocallyIntegrableOn (fun z => m (f z) + g z) (points V) := hc.locallyIntegrableOn V.isOpen.measurableSet
  have hG := N25_2.gff_gffLaw hU hml
  have := hG.1
  have hmeas : Measurable fun k : Fld U => pullAdd V f g k :=
    (N21_2Fin.measurable_pullAdd_chartFamily (U := U) (V := V) (Ω := Unit) (fun _ => f) (fun _ => g) (fun _ => hd) (fun _ => hi)
      (fun _ => hU') (fun _ _ => measurable_const) (fun _ => hg) fun _ _ => measurable_const).comp
      (measurable_id.prodMk (measurable_const (a := ())))
  refine ⟨hmeas.aemeasurable, map_eq_of_gff hV hcl (N26_1Fin.gff_of_char hV hcl hmeas fun φ => ?_)⟩
  obtain ⟨Q, hQ, -, hQp⟩ := N21_2Fin.pullAdd_formula_with_testValues hd hi hU'
  have h4 : (Q φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest (N4_1Field.conf_image V hd hi) φ := by
    funext y; rw [hQ]; rfl
  have hφ : ∀ {k : ℂ → ℝ}, ContinuousOn k (points V) → Integrable fun z => k z * φ z := fun {k} hk => by
    have h1 : tsupport (fun z => k z * φ z) ⊆ tsupport φ := tsupport_mul_subset_right
    refine (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans h1)).1
      (ContinuousOn.integrableOn_compact φ.hasCompactSupport ((hk.mono φ.tsupport_subset).mul φ.continuous.continuousOn))
  have h1 : ∀ k : Fld U, cis (pullAdd V f g k φ) = cis (k (Q φ)) * cis (∫ z, g z * φ z) := fun k => by
    rw [hQp _ hg k]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [h1]
  have h6 : ∫ k : Fld U, cis (k (Q φ)) ∂gffLaw U m = charGaussian (∫ z, m z * Q φ z) (greenCov (points U) (Q φ) (Q φ)) :=
    N26_1Fin.gff_char hU hG (Q φ)
  rw [integral_mul_const, h6]
  have h2 : ∫ z, m z * Q φ z = ∫ z, m (f z) * φ z := by
    rw [h4]; exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (N4_1Field.conf_image V hd hi) φ m
  have h3 : greenCov (points U) (Q φ) (Q φ) = greenCov (points V) φ φ := by
    rw [h4, ← himg]; exact N4_1Field.cov_push (f := f) (m := V) (R := V) hd hi le_rfl φ
  have h5 : ∫ z, (m (f z) + g z) * φ z = (∫ z, m z * Q φ z) + ∫ z, g z * φ z := by
    have h7 : Integrable fun z => m (f z) * φ z := hφ (hm.comp hd.continuousOn hU')
    rw [h2, ← integral_add h7 (hφ hg)]
    exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
  rw [h3, h5]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The law of the disk field of an interior target** (the text of their `N35_3.diskField35`). -/
theorem diskLaw : N49_3Fin.DiskLaw := by
  intro K w hK hw u hu hc
  have hK0 : 0 < K := by linarith
  have hb := N33_1Fin.lch_bij hu
  have h1 := law_pull (U := hWin) (V := dWin) (m := w.mean K) (g := fun z => -chi K * N33_1Fin.trn z) N7_1F.hWin_adm N21_1Pair.diskWin_admissible
    (N33_1Fin.lch_diff (u := u)) (N33_1Fin.lch_inj hu) hb.image_eq (N2_2Integrand.continuousOn_mean w K) (N33_1Fin.trn_cont K)
  have h2 : gffLaw dWin (fun z => w.mean K (localCoord (diskToHalf u) z) + -chi K * N33_1Fin.trn z) =
      gffLaw dWin ((w.circular K u).harmonic K (w.diskConstant K u)) := by
    refine N15_6.gffLaw_congr fun z hz => ?_
    rw [N33_1Fin.points_dWin] at hz
    rw [← mean_disk hw.1.1 hK0 hu hz, N33_1Fin.localCoord_diskToHalf hz]
    rfl
  rw [← h2]
  exact h1

end IGBlueprint.Lib.N62_1Fin.Dk
