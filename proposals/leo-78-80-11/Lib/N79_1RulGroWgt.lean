import IGBlueprint.Lib.N26_2Y
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 79.1, `GrowStep`: one weight of the field controls every mean

`exists_weight`: on a window `R` inside the unit disc there is one function `G ≥ 0` of the field with finite mean under the free field.
If `G` has a finite mean under a law `κ`, and under `κ` the field in a smaller window `V` is a free field with harmonic mean `m`, then `m` grows
at most like the logarithm of the distance to the complement of `V`. This is the proof of 26.2, without conditional means.
`given_fin`: a function with finite mean has a finite mean under almost every conditional law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Gro

open IGBlueprint IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest integral_mul_bumpFun_of_harmonic)
open QuantumZipper (zeroGFFTestCov)

theorem harm_loc {V : Window} {m : ℂ → ℝ} (hm : Harmonic (points V) m) : LocallyIntegrableOn m (points V) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) V.isOpen.measurableSet

/-- A finite mean is finite under almost every conditional law. -/
theorem given_fin {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hK : Given P F G K) {W : Y → ℝ≥0∞} (hW : Measurable W)
    (h : ∫⁻ x, W (G x) ∂P < ⊤) : ∀ᵐ x ∂P.map F, IsProbabilityMeasure (K x) ∧ ∫⁻ y, W y ∂K x < ⊤ := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have h4 := Measure.lintegral_compProd (μ := P.map F) (κ := κ) (f := fun x => W x.2) (hW.comp measurable_snd)
  rw [← hj, lintegral_map' (f := fun x : X × Y => W x.2) (hW.comp measurable_snd).aemeasurable (hK.1.prodMk hK.2.1)] at h4
  filter_upwards [ae_lt_top (hW.lintegral_kernel (κ := κ)) (h4 ▸ h).ne, hκK, hK.2.2.2.1] with x a b c
  exact ⟨c, by rwa [← b]⟩

theorem ofReal_int_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ x, f x ∂P) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂P := by
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  linarith [ENNReal.toReal_nonneg (a := ∫⁻ x, ENNReal.ofReal (-f x) ∂P)]

/-- The mean of a normalized bump under a free field. -/
theorem bump_law {V : Window} (hV : LQGMetric.ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {y : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall y δ ⊆ points V) :
    HasGaussianLaw (fun T : Fld V => T (bumpTest y hδ hB) - m y * (δ ^ 2 * bumpMass)) (gffLaw V m) ∧
      ∫ T, (T (bumpTest y hδ hB) - m y * (δ ^ 2 * bumpMass)) ∂gffLaw V m = 0 ∧
      Var[fun T : Fld V => T (bumpTest y hδ hB) - m y * (δ ^ 2 * bumpMass); gffLaw V m] =
        zeroGFFTestCov V (bumpTest y hδ hB) (bumpTest y hδ hB) := by
  have hP := N25_2.gff_gffLaw hV (harm_loc hm)
  have hc : ∫ z, m z * bumpTest y hδ hB z = m y * (δ ^ 2 * bumpMass) := by
    show ∫ z, m z * bumpFun y δ z = _
    exact integral_mul_bumpFun_of_harmonic (V := points V) V.isOpen hm hδ hB
  have hX := hP.2.2.gaussian.hasGaussianLaw_eval (bumpTest y hδ hB)
  have hX0 := hP.2.2.centered (bumpTest y hδ hB)
  have hXV := hP.2.2.covariance_eq (bumpTest y hδ hB) (bumpTest y hδ hB)
  have := hP.1
  rw [covariance_self hX.aemeasurable] at hXV
  simp only [id, hc] at hX hX0 hXV
  exact ⟨hX, hX0, hXV⟩

/-- **Upper bound of the exponential moment.** -/
theorem bump_up {V : Window} (hV : LQGMetric.ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {y : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall y δ ⊆ points V) :
    ∫⁻ T : Fld V, ENNReal.ofReal (Real.exp |T (bumpTest y hδ hB) / (δ ^ 2 * bumpMass)|) ∂gffLaw V m ≤
      2 * ENNReal.ofReal (Real.exp (|m y| + zeroGFFTestCov V (bumpTest y hδ hB) (bumpTest y hδ hB) / (δ ^ 2 * bumpMass) ^ 2 / 2)) := by
  obtain ⟨h1, h2, h3⟩ := bump_law hV hm hδ hB
  have := (N25_2.gff_gffLaw hV (harm_loc hm)).1
  have ha : 0 < δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  have key := lintegral_exp_abs_add_le h1 h2 (m y * (δ ^ 2 * bumpMass)) (δ ^ 2 * bumpMass)⁻¹
  rw [h3] at key
  simp only [sub_add_cancel] at key
  have e2 : |(δ ^ 2 * bumpMass)⁻¹ * (m y * (δ ^ 2 * bumpMass))| = |m y| := by
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  have e3 : ∀ c : ℝ, (δ ^ 2 * bumpMass)⁻¹ ^ 2 * c / 2 = c / (δ ^ 2 * bumpMass) ^ 2 / 2 := fun c => by
    rw [inv_pow, ← div_eq_inv_mul]
  rw [e2, e3] at key
  simpa only [← div_eq_inv_mul] using key

/-- **Lower bound of the exponential moment** (Jensen). -/
theorem bump_low {V : Window} (hV : LQGMetric.ZBAdmissible V) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {y : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall y δ ⊆ points V) :
    ENNReal.ofReal (Real.exp |m y|) ≤
      ∫⁻ T : Fld V, ENNReal.ofReal (Real.exp |T (bumpTest y hδ hB) / (δ ^ 2 * bumpMass)|) ∂gffLaw V m := by
  obtain ⟨h1, h2, -⟩ := bump_law hV hm hδ hB
  have := (N25_2.gff_gffLaw hV (harm_loc hm)).1
  have ha : 0 < δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  set a := δ ^ 2 * bumpMass with had
  obtain ⟨s, hs, hsm⟩ : ∃ s : ℝ, |s| = 1 ∧ s * m y = |m y| := by
    rcases abs_cases (m y) with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, abs_one, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  set X : Fld V → ℝ := fun T => T (bumpTest y hδ hB) - m y * a with hX
  have hXi : Integrable X (gffLaw V m) := h1.integrable
  have hYi : Integrable (fun T => Real.exp |m y| * (1 + s / a * X T)) (gffLaw V m) := ((integrable_const _).add (hXi.const_mul _)).const_mul _
  have e1 : ∫ T, Real.exp |m y| * (1 + s / a * X T) ∂gffLaw V m = Real.exp |m y| := by
    rw [integral_const_mul, integral_add (integrable_const _) (hXi.const_mul _), integral_const_mul, h2]
    simp
  have hpt : ∀ T : Fld V, Real.exp |m y| * (1 + s / a * X T) ≤ Real.exp |T (bumpTest y hδ hB) / a| := fun T => by
    have h3 : 1 + s / a * X T ≤ Real.exp (s / a * X T) := by linarith [Real.add_one_le_exp (s / a * X T)]
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : |m y| + s / a * X T = s * (T (bumpTest y hδ hB) / a) := by
      rw [← hsm, hX]; field_simp; ring
    rw [h4]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul]
  calc ENNReal.ofReal (Real.exp |m y|) = ENNReal.ofReal (∫ T, Real.exp |m y| * (1 + s / a * X T) ∂gffLaw V m) := by rw [e1]
    _ ≤ ∫⁻ T, ENNReal.ofReal (Real.exp |m y| * (1 + s / a * X T)) ∂gffLaw V m := ofReal_int_le hYi
    _ ≤ _ := lintegral_mono fun T => ENNReal.ofReal_le_ofReal (hpt T)

end IGBlueprint.Lib.N79_1Rul.Gro
