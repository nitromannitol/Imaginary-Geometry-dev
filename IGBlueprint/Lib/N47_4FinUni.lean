import IGBlueprint.Lib.N42_1FinCutP
import IGBlueprint.Lib.N21_1PartsTerminal

/-!
# Node 47.4, the law of the field in the cells: one unit test

`Fr P h m`: the field `h` is a free field of the half-plane with the harmonic mean `m`. For a unit Dirichlet test `v` the coefficient of `h` along `v`
is a standard normal variable independent of the remainder `Rm v m h`.

`core`: let `S` and `T ⊆ S` be known from the remainder, `M` known on `S` from the remainder, and let the conditional characters on `S` be
`cis M * exp (-V/2)`, where `V` is at most `ε` more than the square of the coefficient `∫ v φ`. Then the same characters hold on `T` up to
`√ε + ε/2`. So a set which is known from the remainder of each unit test does not change the conditional law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N21_1Parts (cis_eq norm_cis)

abbrev one (v : HTest) : Fin 1 → HTest := fun _ => v

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {m : ℂ → ℝ}

/-- The remainder of the field after the projection on one test. -/
def Rm (v : HTest) (m : ℂ → ℝ) (h : Ω → HField) (ω : Ω) : HField := remainder (one v) m (h ω)

/-- The coefficient along one test. -/
def Cf (v : HTest) (m : ℂ → ℝ) (h : Ω → HField) (ω : Ω) : ℝ := coefficients (one v) m (h ω) 0

/-- `h` is a free field with harmonic mean `m`. -/
structure Fr (P : Measure Ω) (h : Ω → HField) (m : ℂ → ℝ) : Prop where
  meas : Measurable h
  law : P.map h = gffLaw hWin m
  loc : LocallyIntegrableOn m (points hWin)
  har : InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_zero : cis 0 = 1 := by unfold cis; simp

theorem cis_neg (x : ℝ) : cis (-x) = (starRingEnd ℂ) (cis x) := by
  unfold cis
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem measurable_cis : Measurable cis := by
  unfold cis
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal).mul_const _)

omit mΩ in
theorem apply_split (v : HTest) (φ : HTest) (ω : Ω) : h ω φ = Rm v m h ω φ + Cf v m h ω * ∫ z, v z * φ z := by
  have e : Rm v m h ω = h ω - ∑ i : Fin 1, coefficients (one v) m (h ω) i • regular hWin (one v i) := rfl
  have e2 : Rm v m h ω φ = h ω φ - Cf v m h ω * ∫ z, v z * φ z := by
    rw [e, Fin.sum_univ_one]
    show h ω φ - _ * regular hWin v φ = _
    rw [N2_2Integrand.regular_test]
    rfl
  rw [e2]; ring

theorem Fr.proj [IsProbabilityMeasure P] (F : Fr P h m) : ProjectionTest P ⊥ h m (fun _ => IGBlueprint.H) := by
  refine N2_2Integrand.projectionTest_of (M := fun _ => regular hWin m) bot_le F.meas F.har
    (Eventually.of_forall fun ω => ⟨QuantumZipper.isOpen_H, subset_rfl, F.har⟩) fun φ => ?_
  rw [condExp_bot]
  refine Eventually.of_forall fun ω => ?_
  have h2 := N42_1Fin.char_gff F.loc φ 1
  simp only [one_mul, one_pow] at h2
  rw [N25_2.regular_apply F.loc, ← F.law, integral_map F.meas.aemeasurable] at *
  · rw [← h2]
    exact integral_congr_ae (ae_of_all _ fun ω => (cis_eq _).symm)
  · exact (measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable

theorem meas_Rm (F : Measurable h) (v : HTest) : Measurable (Rm v m h) := (N4_1.measurable_remainder (one v) m).comp F

theorem meas_Cf (F : Measurable h) (v : HTest) : Measurable (Cf v m h) :=
  (measurable_pi_apply 0).comp ((N4_1.measurable_coefficients (one v) m).comp F)

theorem Fr.ind [IsProbabilityMeasure P] (F : Fr P h m) {v : HTest} (hv : OrthonormalTests (one v)) (hs : tsupport (v : ℂ → ℝ) ⊆ IGBlueprint.H) :
    IndepFun (Cf v m h) (Rm v m h) P := by
  have h1 := N4_1.indep_coefficients bot_le F.meas F.proj hv (ae_of_all _ fun _ _ => hs)
  rw [bot_sup_eq] at h1
  have h2 : IndepFun (fun ω => coefficients (one v) m (h ω)) (Rm v m h) P := h1
  exact h2.comp (measurable_pi_apply 0) measurable_id

theorem dir_self {v : HTest} (hv : OrthonormalTests (one v)) (hs : tsupport (v : ℂ → ℝ) ⊆ IGBlueprint.H) :
    greenCov IGBlueprint.H (dirTest v) (dirTest v) = 1 := by
  have h1 := N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H (V := QuantumZipper.H) subset_rfl hs hs
  have h2 := N2_2Integrand.greenCov_eq_inner QuantumZipper.isOpen_H (V := QuantumZipper.H) subset_rfl (dirTest v) (dirTest v)
  have h3 := hv 0 0
  rw [ite_eq_left rfl] at h3
  exact h2.trans (h1.trans h3)

theorem Fr.char [IsProbabilityMeasure P] (F : Fr P h m) {v : HTest} (hv : OrthonormalTests (one v)) (hs : tsupport (v : ℂ → ℝ) ⊆ IGBlueprint.H) (a : ℝ) :
    ∫ ω, cis (Cf v m h ω * a) ∂P = (Real.exp (-a ^ 2 / 2) : ℂ) := by
  have h2 := N42_1Fin.char_gff F.loc (dirTest v) a
  have h3 : ∫ z, m z * dirTest v z = 0 := by
    rw [← N25_2.regular_apply F.loc]
    exact N2_2Integrand.dirTest_eq_zero_of_harmonic QuantumZipper.isOpen_H subset_rfl F.har hs
  have h4 : N42_1Fin.gc IGBlueprint.H (dirTest v) (dirTest v) = 1 := dir_self hv hs
  rw [h3, h4, ← F.law, integral_map F.meas.aemeasurable] at h2
  · have e : ∀ ω, Cf v m h ω * a = a * h ω (dirTest v) := fun ω => by
      unfold Cf
      rw [N2_2Integrand.coefficients_eq (one v) m F.har (h ω) 0, mul_comm]
    simp only [e]
    rw [h2]
    unfold charGaussian
    push_cast
    congr 1
    ring
  · exact (measurable_cis.comp ((LQGMetric.measurable_distOn_apply _).const_mul a)).aestronglyMeasurable

theorem Fr.pull [IsProbabilityMeasure P] (F : Fr P h m) {v : HTest} (hv : OrthonormalTests (one v)) (hs : tsupport (v : ℂ → ℝ) ⊆ IGBlueprint.H) (a : ℝ)
    {A : Set Ω} (hA : Known P (observed (Rm v m h)) A) {G : HField → ℂ} (hG : Measurable G) :
    ∫ ω in A, cis (Cf v m h ω * a) * G (Rm v m h ω) ∂P = (Real.exp (-a ^ 2 / 2) : ℂ) * ∫ ω in A, G (Rm v m h ω) ∂P := by
  obtain ⟨_, ⟨B, hB, rfl⟩, hAB⟩ := hA
  have hR := meas_Rm (m := m) F.meas v
  have e1 : A =ᵐ[P] Rm v m h ⁻¹' B := hAB.mono fun ω e => propext e
  rw [setIntegral_congr_set e1, setIntegral_congr_set e1, ← integral_indicator (hR hB), ← integral_indicator (hR hB)]
  have h1 : IndepFun (fun ω => cis (Cf v m h ω * a)) (fun ω => B.indicator G (Rm v m h ω)) P :=
    (F.ind hv hs).comp (φ := fun x => cis (x * a)) (ψ := B.indicator G) (measurable_cis.comp (measurable_id.mul_const a)) (hG.indicator hB)
  have h2 := h1.integral_fun_mul_eq_mul_integral
    (measurable_cis.comp ((meas_Cf F.meas v).mul_const a)).aestronglyMeasurable ((hG.indicator hB).comp hR).aestronglyMeasurable
  rw [F.char hv hs a] at h2
  have e2 : (Rm v m h ⁻¹' B).indicator (fun ω => cis (Cf v m h ω * a) * G (Rm v m h ω)) = fun ω => cis (Cf v m h ω * a) * B.indicator G (Rm v m h ω) := by
    funext ω
    by_cases hω : Rm v m h ω ∈ B
    · rw [indicator_of_mem (show ω ∈ Rm v m h ⁻¹' B from hω), indicator_of_mem hω]
    · rw [indicator_of_notMem (show ω ∉ Rm v m h ⁻¹' B from hω), indicator_of_notMem hω, mul_zero]
  have e3 : (Rm v m h ⁻¹' B).indicator (fun ω => G (Rm v m h ω)) = fun ω => B.indicator G (Rm v m h ω) := rfl
  rw [e2, e3]
  exact h2

theorem known_nullm {Ω : Type} {𝓡 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (h𝓡 : 𝓡 ≤ mΩ) {A : Set Ω} (hA : Known P 𝓡 A) : NullMeasurableSet A P := by
  obtain ⟨B, hB, e⟩ := hA
  exact ⟨B, h𝓡 _ hB, e.mono fun ω e => propext e⟩

theorem norm_sq_sub (x y : ℝ) : ‖cis x - cis y‖ ^ 2 = 2 - 2 * (cis (x - y)).re := by
  have h1 : ∀ x : ℝ, (cis x).re = Real.cos x ∧ (cis x).im = Real.sin x := fun x => by
    unfold cis
    exact ⟨Complex.exp_ofReal_mul_I_re x, Complex.exp_ofReal_mul_I_im x⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, (h1 x).1, (h1 x).2, (h1 y).1, (h1 y).2, (h1 (x - y)).1,
    Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

theorem exp_diff {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ y - x := by
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (neg_le_neg hxy)
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
  have h5 : 0 < Real.exp (-x) := Real.exp_pos _
  rw [h2]
  nlinarith

/-- **One unit test.** -/
theorem core [IsProbabilityMeasure P] (F : Fr P h m) {v : HTest} (hv : OrthonormalTests (one v)) (hs : tsupport (v : ℂ → ℝ) ⊆ IGBlueprint.H) (φ : HTest)
    {S T : Set Ω} (hS : Known P (observed (Rm v m h)) S) (hT : Known P (observed (Rm v m h)) T) (hTS : T ⊆ S) {M : Ω → ℝ} {M' : HField → ℝ}
    (hM' : Measurable M') (hM : ∀ᵐ ω ∂P, ω ∈ S → M ω = M' (Rm v m h ω)) {V : Ω → ℝ} (hVm : AEMeasurable V (P.restrict S)) {ε : ℝ} (hε : 0 < ε)
    (hV : ∀ᵐ ω ∂P, ω ∈ S → (∫ z, v z * φ z) ^ 2 ≤ V ω ∧ V ω ≤ (∫ z, v z * φ z) ^ 2 + ε)
    (hk : ∫ ω in S, cis (h ω φ - M ω) ∂P = ∫ ω in S, (Real.exp (-V ω / 2) : ℂ) ∂P) :
    ‖∫ ω in T, cis (h ω φ) ∂P - ∫ ω in T, cis (M ω) * (Real.exp (-V ω / 2) : ℂ) ∂P‖ ≤ (√ε + ε / 2) * P.real S := by
  set a := ∫ z, v z * φ z with ha
  set c := Real.exp (-a ^ 2 / 2) with hc
  have hR := meas_Rm (m := m) F.meas v
  have hle : observed (Rm v m h) ≤ mΩ := hR.comap_le
  have hSn := known_nullm (𝓡 := observed (Rm v m h)) hle hS
  have hTn := known_nullm (𝓡 := observed (Rm v m h)) hle hT
  set G : HField → ℂ := fun g => cis (g φ) with hG
  set N : HField → ℂ := fun g => cis (M' g) with hN
  have hφ : Measurable fun g : HField => g φ := LQGMetric.measurable_distOn_apply φ
  have hGm : Measurable G := measurable_cis.comp hφ
  have hNm : Measurable N := measurable_cis.comp hM'
  have bd : ∀ (Q : Measure Ω) [IsFiniteMeasure Q] {f : Ω → ℂ}, AEStronglyMeasurable f Q → (∀ᵐ ω ∂Q, ‖f ω‖ ≤ 2) → Integrable f Q :=
    fun Q _ f hf hb => Integrable.of_bound hf 2 hb
  have aeS : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, ω ∈ S → p ω) → ∀ᵐ ω ∂P.restrict S, p ω := fun hp => (ae_restrict_iff'₀ hSn).2 hp
  have aeT : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, ω ∈ S → p ω) → ∀ᵐ ω ∂P.restrict T, p ω := fun hp =>
    (ae_restrict_iff'₀ hTn).2 (hp.mono fun ω a b => a (hTS b))
  -- the characters on the remainder
  have k1 : ∫ ω in S, cis (Rm v m h ω φ - M' (Rm v m h ω)) ∂P = ∫ ω in S, (Real.exp (-(V ω - a ^ 2) / 2) : ℂ) ∂P := by
    have h1 := F.pull hv hs a hS (G := fun g => cis (g φ - M' g)) (measurable_cis.comp (hφ.sub hM'))
    have h2 : ∫ ω in S, cis (h ω φ - M ω) ∂P = ∫ ω in S, cis (Cf v m h ω * a) * cis (Rm v m h ω φ - M' (Rm v m h ω)) ∂P :=
      integral_congr_ae ((aeS hM).mono fun ω e => by
        show cis (h ω φ - M ω) = cis (Cf v m h ω * a) * cis (Rm v m h ω φ - M' (Rm v m h ω))
        rw [← cis_add, apply_split (m := m) v φ ω, e]
        congr 1; ring)
    have h3 : ∫ ω in S, (Real.exp (-V ω / 2) : ℂ) ∂P = (c : ℂ) * ∫ ω in S, (Real.exp (-(V ω - a ^ 2) / 2) : ℂ) ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show ((Real.exp (-V ω / 2) : ℝ) : ℂ) = (c : ℂ) * ((Real.exp (-(V ω - a ^ 2) / 2) : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, hc, ← Real.exp_add]
      congr 2; ring
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    refine mul_left_cancel₀ hc0 ?_
    rw [← h3, ← hk, h2, h1]
  -- the characters are close to those of `M'`
  have hb1 : ∀ x y : ℝ, ‖cis x - cis y‖ ≤ 2 := fun x y => (norm_sub_le _ _).trans (by rw [norm_cis, norm_cis]; norm_num)
  have hVint : Integrable (fun ω => Real.exp (-(V ω - a ^ 2) / 2)) (P.restrict S) := by
    refine Integrable.of_bound (((hVm.sub_const _).neg.div_const _).exp.aestronglyMeasurable) 1 ?_
    filter_upwards [aeS hV] with ω e
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith [e.1])
  have hD : ∀ (Q : Measure Ω) [IsFiniteMeasure Q], Integrable (fun ω => ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖) Q := fun Q _ =>
    (Integrable.of_bound ((hGm.comp hR).sub (hNm.comp hR)).aestronglyMeasurable 2 (ae_of_all _ fun ω => hb1 _ _)).norm
  have k2 : ∫ ω in S, ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ ^ 2 ∂P ≤ ε * P.real S := by
    have e1 : ∀ ω, ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ ^ 2 = 2 - 2 * (cis (Rm v m h ω φ - M' (Rm v m h ω))).re := fun ω => norm_sq_sub _ _
    have hi : Integrable (fun ω => cis (Rm v m h ω φ - M' (Rm v m h ω))) (P.restrict S) :=
      Integrable.of_bound (measurable_cis.comp ((hφ.sub hM').comp hR)).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis _).le)
    have e2 : ∫ ω in S, (cis (Rm v m h ω φ - M' (Rm v m h ω))).re ∂P = ∫ ω in S, Real.exp (-(V ω - a ^ 2) / 2) ∂P := by
      have h1 := congrArg Complex.re k1
      rw [show (∫ ω in S, cis (Rm v m h ω φ - M' (Rm v m h ω)) ∂P).re = ∫ ω in S, (cis (Rm v m h ω φ - M' (Rm v m h ω))).re ∂P from
        (integral_re hi).symm, integral_complex_ofReal, Complex.ofReal_re] at h1
      exact h1
    have hire : Integrable (fun ω => (cis (Rm v m h ω φ - M' (Rm v m h ω))).re) (P.restrict S) := hi.re
    simp only [e1]
    rw [integral_sub (integrable_const _) (hire.const_mul 2), integral_const_mul]
    rw [e2, ← integral_const_mul, ← integral_sub (integrable_const _) (hVint.const_mul 2)]
    calc ∫ ω in S, (2 - 2 * Real.exp (-(V ω - a ^ 2) / 2)) ∂P ≤ ∫ ω in S, ε ∂P := by
          refine integral_mono_ae ((integrable_const _).sub (hVint.const_mul 2)) (integrable_const _) ?_
          filter_upwards [aeS hV] with ω e
          have := Real.add_one_le_exp (-(V ω - a ^ 2) / 2)
          show 2 - 2 * Real.exp (-(V ω - a ^ 2) / 2) ≤ ε
          linarith [e.2]
      _ = ε * P.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hsq : 0 < √ε := Real.sqrt_pos.2 hε
  have hss : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have k3 : ∫ ω in S, ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ ∂P ≤ √ε * P.real S := by
    have hD2 : Integrable (fun ω => ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ ^ 2) (P.restrict S) :=
      Integrable.of_bound (((hGm.comp hR).sub (hNm.comp hR)).norm.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hb1 (Rm v m h ω φ) (M' (Rm v m h ω)), norm_nonneg (cis (Rm v m h ω φ) - cis (M' (Rm v m h ω)))])
    calc _ ≤ ∫ ω in S, ((2 * √ε)⁻¹ * ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ ^ 2 + √ε / 2) ∂P := by
          refine integral_mono (hD _) ((hD2.const_mul _).add (integrable_const _)) fun ω => ?_
          set x := ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖
          show x ≤ (2 * √ε)⁻¹ * x ^ 2 + √ε / 2
          have e3 : (2 * √ε)⁻¹ * x ^ 2 + √ε / 2 - x = (2 * √ε)⁻¹ * (x - √ε) ^ 2 := by field_simp; ring
          have : 0 ≤ (2 * √ε)⁻¹ * (x - √ε) ^ 2 := by positivity
          linarith
      _ = (2 * √ε)⁻¹ * ∫ ω in S, ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ ^ 2 ∂P + √ε / 2 * P.real S := by
          rw [integral_add (hD2.const_mul _) (integrable_const _), integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (P.real S)]
      _ ≤ (2 * √ε)⁻¹ * (ε * P.real S) + √ε / 2 * P.real S := by gcongr
      _ = √ε * P.real S := by
          have : (2 * √ε)⁻¹ * ε = √ε / 2 := by
            rw [inv_mul_eq_div, div_eq_div_iff (by positivity) (by norm_num)]
            linarith
          rw [← mul_assoc, this]; ring
  -- the difference on `T`
  have hexp : ∀ᵐ ω ∂P, ω ∈ S → |c - Real.exp (-V ω / 2)| ≤ ε / 2 := by
    filter_upwards [hV] with ω e hω
    have := exp_diff (x := a ^ 2 / 2) (y := V ω / 2) (by positivity) (by linarith [(e hω).1])
    rw [hc, show -a ^ 2 / 2 = -(a ^ 2 / 2) by ring, show -V ω / 2 = -(V ω / 2) by ring]
    linarith [(e hω).2]
  have k4 : ∫ ω in T, cis (h ω φ) ∂P = ∫ ω in T, (c : ℂ) * cis (Rm v m h ω φ) ∂P := by
    rw [integral_const_mul, ← F.pull hv hs a hT hGm]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      show cis (h ω φ) = cis (Cf v m h ω * a) * cis (Rm v m h ω φ)
      rw [← cis_add, apply_split (m := m) v φ ω, add_comm])
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
  have hc0 : 0 < c := Real.exp_pos _
  have hVT : AEMeasurable V (P.restrict T) := hVm.mono_measure (Measure.restrict_mono hTS le_rfl)
  have hi1 : Integrable (fun ω => (c : ℂ) * cis (Rm v m h ω φ)) (P.restrict T) :=
    Integrable.of_bound ((hGm.comp hR).const_mul _).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]; exact hc1)
  have hi2 : Integrable (fun ω => N (Rm v m h ω) * (Real.exp (-V ω / 2) : ℂ)) (P.restrict T) := by
    refine Integrable.of_bound ((hNm.comp hR).aemeasurable.mul (Complex.measurable_ofReal.comp_aemeasurable ((hVT.neg.div_const _).exp))).aestronglyMeasurable 1 ?_
    filter_upwards [aeT hV] with ω e
    rw [norm_mul, hN]
    show ‖cis _‖ * _ ≤ 1
    rw [norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [e.1, sq_nonneg a])
  have k5 : ∫ ω in T, cis (M ω) * (Real.exp (-V ω / 2) : ℂ) ∂P = ∫ ω in T, N (Rm v m h ω) * (Real.exp (-V ω / 2) : ℂ) ∂P :=
    integral_congr_ae ((aeT hM).mono fun ω e => by
      show cis (M ω) * _ = cis (M' _) * _
      rw [e])
  rw [k4, k5, ← integral_sub hi1 hi2]
  have hb2 : ∀ᵐ ω ∂P, ω ∈ S → ‖(c : ℂ) * cis (Rm v m h ω φ) - N (Rm v m h ω) * (Real.exp (-V ω / 2) : ℂ)‖ ≤
      ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ + ε / 2 := by
    filter_upwards [hexp] with ω e hω
    have e4 : (c : ℂ) * cis (Rm v m h ω φ) - N (Rm v m h ω) * (Real.exp (-V ω / 2) : ℂ) =
        (c : ℂ) * (cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))) + cis (M' (Rm v m h ω)) * ((c - Real.exp (-V ω / 2) : ℝ) : ℂ) := by
      show _ - cis (M' _) * _ = _
      push_cast; ring
    rw [e4]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1
    · rw [norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact e hω
  calc _ ≤ ∫ ω in T, (‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ + ε / 2) ∂P :=
        norm_integral_le_of_norm_le ((hD _).add (integrable_const _)) (aeT hb2)
    _ ≤ ∫ ω in S, (‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ + ε / 2) ∂P :=
        setIntegral_mono_set ((hD _).add (integrable_const _)) (ae_of_all _ fun ω => by positivity) (LE.le.eventuallySubset hTS)
    _ = ∫ ω in S, ‖cis (Rm v m h ω φ) - cis (M' (Rm v m h ω))‖ ∂P + ε / 2 * P.real S := by
        rw [integral_add (hD _) (integrable_const _), setIntegral_const, smul_eq_mul, mul_comm (P.real S)]
    _ ≤ (√ε + ε / 2) * P.real S := by rw [add_mul]; linarith

end IGBlueprint.Lib.N47_4Fin
