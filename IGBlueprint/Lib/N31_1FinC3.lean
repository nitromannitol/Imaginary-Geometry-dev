import IGBlueprint.Lib.N31_1FinCoreStm
import IGBlueprint.Lib.N21_2FinWP
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N2_3Restrict

/-!
# Node 31.1: the law of the plane field read from the disc field

The disc field with its harmonic mean, read in the plane by `planeField`, is the Gaussian field on the exterior of the past
with the mean of the ray (`fieldLaw_full`). In a smaller window `W` it is the restriction to `W` of this field
(`fieldLaw_restrict`). It is not `gffLaw W`: its covariance is the Green function of the whole exterior. So the statement
`FieldLaw` of `N31_1FinCoreStm`, with an arbitrary `W` in the exterior, is false, and `FieldLawFull` has `W` equal to
the exterior. `adm_exterior`: the exterior is admissible, by the conformal map to the punctured disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

/-- **The plane field read from the disc field**, on the whole exterior of the past up to the capacity time zero. -/
def FieldLawFull : Prop :=
  ∀ {p : Seed}, p.good → ∀ {e : PlaneRay}, e.generated →
    LQGMetric.ZBAdmissible (win (e.exterior 0)) ∧
    (gffLaw dWin ((e.lifted p.ρ 0).harmonic p.q p.C)).map (planeField (win (e.exterior 0)) e p 0) =
      gffLaw (win (e.exterior 0)) (e.extMean p 0)

variable {e : PlaneRay} {s : ℝ}

theorem isOpen_ext (he : e.generated) (s : ℝ) : IsOpen (e.exterior s) :=
  (rd he s).1.1.2.1.1.preimage OnePoint.continuous_coe

theorem points_win_ext (he : e.generated) (s : ℝ) : points (win (e.exterior s)) = e.exterior s :=
  (isOpen_ext he s).interior_eq

/-- **The exterior of the past is admissible.** -/
theorem adm_exterior (he : e.generated) (s : ℝ) : LQGMetric.ZBAdmissible (win (e.exterior s)) := by
  have hf := rd he s
  have hpo : IsOpen (puncDisc : Set ℂ) := isOpen_puncDisc
  have hE := points_win_ext he s
  have hj : SupercriticalConformalCovariance.IsConformalBijection (e.jCoord s) (win (e.exterior s))
      (⟨puncDisc, hpo⟩ : TopologicalSpace.Opens ℂ) := by
    refine ⟨(differentiableOn_jCoord hf).mono hE.subset, fun z hz => jCoord_mem hf (hE.subset hz), fun x hx y hy h => ?_,
      fun w hw => ⟨chart (e.inv s) w, hE.superset ((exterior_eq hf).subset ⟨w, hw, rfl⟩), jCoord_chart hf hw⟩⟩
    rw [← chart_jCoord hf (hE.subset hx), h, chart_jCoord hf (hE.subset hy)]
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf hj
    (LQGMetric.zbAdmissible_of_isBounded (isBounded_ball.subset sdiff_subset))

/-- The covariance on the exterior, read in the disc. -/
theorem green_ext (he : e.generated) {W : Window} (hW : points W ⊆ e.exterior s) {φ : Test W} {ψ : Test dWin}
    (hψ : IsPush (e.jCoord s) W φ ψ) :
    greenCov (points (win (e.exterior s))) φ φ = greenCov (points dWin) ψ ψ := by
  have h := green_step he s 0 hW hψ
  rw [NNReal.coe_zero, add_zero, N21_1Pair.radial_residual_zero ((inward_valid he s).2 0
    (show ((0 : ℝ≥0) : ℝ≥0∞) < ⊤ from ENNReal.coe_lt_top))] at h
  rw [N21_1Pair.points_diskWin, ← h, points_win_ext he s]
  have hdom : IsOpen (unboundedComp (e.trace s)) := (rd he s).1.1.2.1.1
  have hc := trace_closed he s
  have hsub : e.exterior s ⊆ e.outside s := planePart_subset_compl hdom
  have hr : IsOpen (e.outside s \ e.exterior s) := isOpen_compl_diff_planePart hc hdom
  have h0 : ∀ z ∈ e.outside s \ e.exterior s, φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => hz.2 (hW (φ.tsupport_subset h'))
  exact (greenCov_congr_of hr.measurableSet h0 h0 fun μ hμ =>
    dualNormSq_piece hc.isOpen_compl (isOpen_ext he s) hsub hr hμ).symm

/-- The characters of the plane field read from the disc field. -/
theorem plane_char (he : e.generated) (p : Seed) {W : Window} (hW : points W ⊆ e.exterior s) (φ : Test W) :
    ∫ k, cis (planeField W e p s k φ) ∂gffLaw dWin ((e.lifted p.ρ s).harmonic p.q p.C) =
      charGaussian (∫ z, e.extMean p s z * φ z) (greenCov (points (win (e.exterior s))) φ φ) := by
  obtain ⟨ψ, hψ, -⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) φ
  have h1 : ∀ k : DiskField, cis (planeField W e p s k φ) =
      cis (∫ z, e.chartTerm p s z * φ z) * cis (k ψ) := fun k => by
    rw [← N21_2.cis_add]
    congr 1
    unfold planeField
    rw [hψ.apply (jd he hW) (ji he hW) (jm he hW) (contOn_chartTerm he p hW)]
    ring
  have i1 := integrable_window φ (contOn_extMean he p hW)
  have i2 := integrable_window φ (contOn_chartTerm he p hW)
  simp only [h1]
  rw [integral_const_mul, gffLaw_char (N21_1Pair.locallyIntegrable_diskHarmonic _ _ _), cis_charGaussian,
    green_ext he hW hψ, hψ.integral (jd he hW) (ji he hW) (jm he hW)]
  congr 1
  have e1 : (fun z => (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) * φ z) = fun z =>
      e.extMean p s z * φ z - e.chartTerm p s z * φ z := by
    funext z; unfold PlaneRay.extMean; ring
  rw [e1, integral_sub i1 i2, sub_add_cancel]

theorem measurable_plane (he : e.generated) (p : Seed) {W : Window} (hW : points W ⊆ e.exterior s) :
    Measurable (planeField W e p s : DiskField → Fld W) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) φ
  have h1 : (fun k : DiskField => planeField W e p s k φ) = fun k => k ψ + ∫ z, e.chartTerm p s z * φ z :=
    funext fun k => hψ.apply (jd he hW) (ji he hW) (jm he hW) (contOn_chartTerm he p hW) k
  rw [h1]
  exact (N25_2.measurable_eval ψ).add_const _

theorem asTest_coe {U V : Window} (h : V ≤ U) (φ : Test V) : ((asTest U φ : Test U) : ℂ → ℝ) = φ := by
  funext z
  rw [N2_3R.asTest_eq h]
  simp [N2_3R.incl, TestFunction.monoCLM_apply, h]

/-- **In a window outside the past the plane field is the restriction of the field on the exterior.** -/
theorem fieldLaw_restrict (he : e.generated) (p : Seed) {W : Window} (hW : points W ⊆ e.exterior s) :
    (gffLaw dWin ((e.lifted p.ρ s).harmonic p.q p.C)).map (planeField W e p s) =
      (gffLaw (win (e.exterior s)) (e.extMean p s)).map (restrictField W) := by
  have hE := points_win_ext he s
  have hWE : W ≤ win (e.exterior s) := hW.trans hE.superset
  have hloc : LocallyIntegrableOn (e.extMean p s) (points (win (e.exterior s))) :=
    (contOn_extMean he p hE.subset).locallyIntegrableOn (win (e.exterior s)).isOpen.measurableSet
  have hG := N25_2.gff_gffLaw (adm_exterior he s) hloc
  have := hG.1
  have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible
    (N21_1Pair.locallyIntegrable_diskHarmonic (e.lifted p.ρ s) p.q p.C)
  have hm := measurable_plane he p hW
  have hr : Measurable (restrictField W : Fld (win (e.exterior s)) → Fld W) := N2_3R.measurable_restrictField hWE
  refine finite_law_fld fun φ => ?_
  rw [integral_map hm.aemeasurable (measurable_cis_pair φ).aestronglyMeasurable,
    integral_map hr.aemeasurable (measurable_cis_pair φ).aestronglyMeasurable, plane_char he p hW φ]
  have h2 : ∀ h : Fld (win (e.exterior s)), cis (restrictField W h φ) = cis (h (asTest (win (e.exterior s)) φ)) :=
    fun h => by rw [N2_3R.restrictField_apply hWE]
  have h3 : ((asTest (win (e.exterior s)) φ : Test (win (e.exterior s))) : ℂ → ℝ) = φ := asTest_coe hWE φ
  simp only [h2]
  have h4 := N26_1Fin.gff_char (adm_exterior he s) hG (asTest (win (e.exterior s)) φ)
  rw [h3] at h4
  exact h4.symm

/-- **On the whole exterior the plane field is the Gaussian field with the mean of the ray.** -/
theorem fieldLaw_full (he : e.generated) (p : Seed) (s : ℝ) :
    (gffLaw dWin ((e.lifted p.ρ s).harmonic p.q p.C)).map (planeField (win (e.exterior s)) e p s) =
      gffLaw (win (e.exterior s)) (e.extMean p s) := by
  have hE := points_win_ext he s
  have h1 := fieldLaw_restrict he p (W := win (e.exterior s)) hE.subset
  have h2 : (restrictField (win (e.exterior s)) : Fld (win (e.exterior s)) → _) = id := funext fun h =>
    N25_2.fld_ext fun φ => by
      rw [N2_3R.restrictField_apply le_rfl]
      exact congrArg h (DFunLike.coe_injective (asTest_coe le_rfl φ))
  rwa [h2, Measure.map_id] at h1

/-- **The corrected statement.** -/
theorem fieldLawFull : FieldLawFull := fun _ _ he => ⟨adm_exterior he 0, fieldLaw_full he _ 0⟩

end IGBlueprint.Lib.N31_1Fin
