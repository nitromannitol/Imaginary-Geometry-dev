import IGBlueprint.Lib.N27_6FinFbC
import IGBlueprint.Lib.N27_6FinFbE
import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N42_1FinHarm

/-!
# Node 27.6: tools for the growth of the mean

`exp_lint`: the exponential moments of a Gaussian field. `exp_mean`: the exponential of a harmonic function is bounded by its
averages. `SS`: the compact sets of centres at the scale `2⁻ⁿ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib LQGMetric IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest tsupport_bumpFun_subset
  integral_mul_bumpFun_of_harmonic)
open LQGMetric.GM (radProf radProf_nonneg contDiff_radProf)

/-- **The exponential moments.** -/
theorem exp_lint {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω}
    [IsProbabilityMeasure Γ] {h : Ω → Fld U} (hh : Measurable h) {M : Fld U}
    (hc : ∀ φ : Test U, ∫ x, cis (h x φ) ∂Γ = charGaussian (M φ) (greenCov (points A) φ φ)) (φ : Test U) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * h x φ)) ∂Γ =
      ENNReal.ofReal (Real.exp (c * M φ + greenCov (points A) φ φ * c ^ 2 / 2)) := by
  have hl := N37_4Fin.dev_law hU hAU hh hc φ
  have hv := N26_1Fin.greenCov_nonneg hU hAU φ
  have hm := N37_4Fin.measurable_dev (M := M) hh φ
  have h1 := N42_1Fin.exp_moment hm.aemeasurable hv hl c
  have h2 : Integrable (fun x => Real.exp (c * N37_4Fin.dev h M φ x)) Γ := by
    by_contra h3
    rw [integral_undef h3] at h1
    exact (Real.exp_pos _).ne h1
  have e : ∀ x, Real.exp (c * h x φ) = Real.exp (c * M φ) * Real.exp (c * N37_4Fin.dev h M φ x) := fun x => by
    rw [← Real.exp_add]; congr 1; unfold N37_4Fin.dev; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (h2.const_mul _) (ae_of_all _ fun x => by positivity), integral_const_mul, h1,
    ← Real.exp_add]
  congr 2; ring

/-- **Exponentials of harmonic functions.** -/
theorem exp_mean {A : Set ℂ} (hA : IsOpen A) {f : ℂ → ℝ} (hf : Harmonic A f) {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall w δ ⊆ A) : ENNReal.ofReal (Real.exp (f w) * (δ ^ 2 * bumpMass)) ≤
      ENNReal.ofReal (expNegInvGlue 1) * ∫⁻ y in closedBall w δ, ENNReal.ofReal (Real.exp (f y)) := by
  have he0 : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
  have hfc : ContinuousOn f (closedBall w δ) := fun z hz => (hf z (hB hz)).1.continuousAt.continuousWithinAt
  have hbc : Continuous (bumpFun w δ) := (InteractingSLE.GFF.contDiff_bumpFun w δ).continuous
  have hK := isCompact_closedBall w δ
  have hz : ∀ z ∉ closedBall w δ, bumpFun w δ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_bumpFun_subset hδ h)
  have hn : ∀ z, 0 ≤ bumpFun w δ z := fun z => radProf_nonneg _ _
  have hle : ∀ z, bumpFun w δ z ≤ expNegInvGlue 1 := fun z => radProf_one_le _
  have h1 := integral_mul_bumpFun_of_harmonic hA hf hδ hB
  have h0 : ∫ z, bumpFun w δ z = δ ^ 2 * bumpMass := by
    have := integral_mul_bumpFun (fun _ => 1) w hδ
    simpa [integral_radProf_one] using this
  have hs : ∀ F : ℂ → ℝ, ∫ z, F z * bumpFun w δ z = ∫ z in closedBall w δ, F z * bumpFun w δ z := fun F =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by rw [hz z h, mul_zero]).symm
  have i0 : IntegrableOn (bumpFun w δ) (closedBall w δ) := hbc.continuousOn.integrableOn_compact hK
  have i1 : IntegrableOn (fun z => f z * bumpFun w δ z) (closedBall w δ) := (hfc.mul hbc.continuousOn).integrableOn_compact hK
  have i2 : IntegrableOn (fun z => Real.exp (f z)) (closedBall w δ) :=
    (Real.continuous_exp.comp_continuousOn hfc).integrableOn_compact hK
  have key : Real.exp (f w) * (δ ^ 2 * bumpMass) ≤ expNegInvGlue 1 * ∫ z in closedBall w δ, Real.exp (f z) := by
    have h2 : ∫ z in closedBall w δ, Real.exp (f w) * ((1 - f w) * bumpFun w δ z + f z * bumpFun w δ z) =
        Real.exp (f w) * (δ ^ 2 * bumpMass) := by
      rw [integral_const_mul, integral_add (i0.const_mul _) i1, integral_const_mul, ← hs, h1]
      have h3 := hs fun _ => 1
      simp only [one_mul] at h3
      rw [← h3, h0]; ring
    rw [← h2, ← integral_const_mul]
    refine integral_mono (((i0.const_mul _).add i1).const_mul _) (i2.const_mul _) fun z => ?_
    have h4 : Real.exp (f w) * (1 - f w + f z) ≤ Real.exp (f z) := by
      have h5 := Real.add_one_le_exp (f z - f w)
      have h6 : Real.exp (f z) = Real.exp (f w) * Real.exp (f z - f w) := by rw [← Real.exp_add]; congr 1; ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    calc Real.exp (f w) * ((1 - f w) * bumpFun w δ z + f z * bumpFun w δ z)
        = Real.exp (f w) * (1 - f w + f z) * bumpFun w δ z := by ring
      _ ≤ Real.exp (f z) * bumpFun w δ z := mul_le_mul_of_nonneg_right h4 (hn z)
      _ ≤ Real.exp (f z) * expNegInvGlue 1 := mul_le_mul_of_nonneg_left (hle z) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  refine (ENNReal.ofReal_le_ofReal key).trans_eq ?_
  rw [ENNReal.ofReal_mul he0, ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun z => (Real.exp_pos _).le)]

/-- The centres at the scale `2⁻ⁿ` in a ball. -/
def SS (U : Window) (n j : ℕ) : Set ℂ := closedBall 0 (j + 1) ∩ {y | 2 * (1 / 2 : ℝ) ^ n ≤ infDist y (points U)ᶜ}

theorem SS_cpt (U : Window) (n j : ℕ) : IsCompact (SS U n j) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))

theorem sc_pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity

theorem SS_ball {U : Window} {n j : ℕ} {y : ℂ} (hy : y ∈ SS U n j) : closedBall y ((1 / 2) ^ n) ⊆ points U := fun v hv => by
  by_contra h
  have h1 := infDist_le_dist_of_mem (x := y) (show v ∈ (points U)ᶜ from h)
  have h2 := mem_closedBall'.1 hv
  have h3 : 2 * (1 / 2 : ℝ) ^ n ≤ infDist y (points U)ᶜ := hy.2
  linarith [sc_pos n]

theorem SS_thick (U : Window) (n j : ℕ) : cthickening ((1 / 2) ^ n) (SS U n j) ⊆ points U := by
  rw [(SS_cpt U n j).cthickening_eq_biUnion_closedBall (sc_pos n).le]
  exact iUnion₂_subset fun y hy => SS_ball hy

/-- The averages at the scale `2⁻ⁿ`. -/
def bf (U : Window) (n j : ℕ) (X : Fld U) (y : ℂ) : ℝ := bumpField (SS U n j) (sc_pos n) (SS_thick U n j) X y

/-- The exponential integral of the averages. -/
def GG (U : Window) (c : ℝ) (X : Fld U) : ℝ≥0∞ := ∑' n : ℕ, ∑' j : ℕ, ENNReal.ofReal ((1 / 4) ^ n * (1 / ((j : ℝ) + 1)) ^ 4) *
  ∫⁻ y in SS U n j, (ENNReal.ofReal (Real.exp (c * bf U n j X y)) + ENNReal.ofReal (Real.exp (-c * bf U n j X y)))

theorem measurable_bf {Ω : Type} [MeasurableSpace Ω] {U : Window} (n j : ℕ) {X : Ω → Fld U} (hX : Measurable X) (c : ℝ) :
    Measurable fun p : Ω × ℂ => ENNReal.ofReal (Real.exp (c * bf U n j (X p.1) p.2)) :=
  (Real.measurable_exp.comp ((measurable_bumpField (SS_cpt U n j) (sc_pos n) (SS_thick U n j) hX).const_mul c)).ennreal_ofReal

end IGBlueprint.Lib.N27_6Fin
