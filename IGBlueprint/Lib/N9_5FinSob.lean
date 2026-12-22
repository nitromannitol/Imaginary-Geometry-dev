import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.S04Path

/-!
# Node 9.5, final part: regularity, and uniqueness off a thin set

* `neg_smooth`: a zero-boundary field with a smooth mean is almost surely in `H^{-s}` for `s > 0`;
* `neg_bdd`: so is a bounded measurable function;
* `law_off`: two laws on `H^{-s}` fields with the same characters off a thin closed set agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ContDiff FourierTransform

namespace IGBlueprint.Lib.N9_5Fin

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.Sobolev
open IGBlueprint.Lib.N4_7 (NegSob)

variable {U : Window}

theorem neg_add {s : ℝ} {S T : Fld U} (hS : NegSobolev s S) (hT : NegSobolev s T) :
    NegSobolev s (S + T) := by
  intro K hK hKc
  obtain ⟨C, hC, h1⟩ := hS K hK hKc
  obtain ⟨D, hD, h2⟩ := hT K hK hKc
  refine ⟨2 * C + 2 * D, by positivity, fun φ hφ => ?_⟩
  have h3 := h1 φ hφ
  have h4 := h2 φ hφ
  show (S φ + T φ) ^ 2 ≤ _
  nlinarith [sq_nonneg (S φ - T φ)]

/-- The `L²` norm is below every Sobolev norm of positive order. -/
theorem l2_le {s : ℝ} (hs : 0 ≤ s) (φ : Test U) : ∫ z, φ z ^ 2 ≤ IGBlueprint.sobolevSq s φ := by
  have h1 := φ.contDiff
  have h2 := φ.hasCompactSupport
  have h3 := N4_7Reg.sobolevSq_le_sobIG h1 h2 hs
  have hi := N4_7Reg.integrable_weight h1 h2 hs
  have hF := fourier_cplx_eq h1 h2
  have h4 : ∫ z, φ z ^ 2 = ∫ η : ℂ, ‖𝓕 (cplx φ) η‖ ^ 2 := by
    rw [hF]
    refine Eq.trans ?_ (SchwartzMap.integral_norm_sq_fourier (schwartzCplx h1 h2)).symm
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show φ z ^ 2 = ‖((φ z : ℝ) : ℂ)‖ ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h5 : ∫ η : ℂ, ‖𝓕 (cplx φ) η‖ ^ 2 ≤ ∫ η : ℂ, (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (cplx φ) η‖ ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
      (Eventually.of_forall fun η => ?_)
    exact le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (by nlinarith [norm_nonneg η]) hs)
  have h6 : InteractingSLE.Sobolev.sobolevSq s φ =
      ENNReal.ofReal (∫ η : ℂ, (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (cplx φ) η‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun η => by positivity)]
    unfold InteractingSLE.Sobolev.sobolevSq sobWeight
    simp only [mul_comm]
  rw [h6, ← ENNReal.ofReal_mul (by positivity)] at h3
  have h7 : 0 ≤ N4_7.sobIG s φ := integral_nonneg fun ξ => by positivity
  have h8 := (ENNReal.ofReal_le_ofReal_iff h7).1 h3
  have h9 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
  have h10 : 0 ≤ ∫ η : ℂ, (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (cplx φ) η‖ ^ 2 :=
    integral_nonneg fun ξ => by positivity
  rw [h4]
  refine h5.trans ((le_mul_of_one_le_left h10 h9).trans h8)

theorem neg_bdd {u : ℂ → ℝ} {C : ℝ} (hu : Measurable u) (hC : ∀ z, |u z| ≤ C) {s : ℝ}
    (hs : 0 ≤ s) : NegSobolev s (regular U u) := by
  have hloc : LocallyIntegrableOn u (points U) :=
    ((locallyIntegrable_const C).mono hu.aestronglyMeasurable (Eventually.of_forall fun z =>
      (hC z).trans (le_abs_self C))).locallyIntegrableOn _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  intro K hK hKc
  set V := (volume K).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C ^ 2 * V + 1, by positivity, fun φ hφ => ?_⟩
  have hφc := φ.continuous
  have hi1 : IntegrableOn (fun z => |φ z|) K := (hφc.abs.continuousOn).integrableOn_compact hKc
  have hi2 : IntegrableOn (fun z => φ z ^ 2) K := ((hφc.pow 2).continuousOn).integrableOn_compact hKc
  have h0 : ∀ z ∉ K, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
  have e2 : ∫ z in K, φ z ^ 2 = ∫ z, φ z ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [h0 z hz]; norm_num
  have e1 : ∫ z in K, |φ z| = ∫ z, |φ z| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [h0 z hz, abs_zero]
  set A := ∫ z, |φ z|
  set B := ∫ z, φ z ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 ≤ B - 2 * t * A + t ^ 2 * V := fun t => by
    have h1 : 0 ≤ ∫ z in K, (|φ z| - t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : ∫ z in K, (|φ z| - t) ^ 2 = ∫ z in K, (φ z ^ 2 - 2 * t * |φ z| + t ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun z => by
        show (|φ z| - t) ^ 2 = φ z ^ 2 - 2 * t * |φ z| + t ^ 2
        rw [sub_sq, sq_abs]; ring)
    have hc : IntegrableOn (fun _ : ℂ => t ^ 2) K := integrableOn_const hKc.measure_lt_top.ne
    have h3 : ∫ z in K, (φ z ^ 2 - 2 * t * |φ z| + t ^ 2) =
        (∫ z in K, (φ z ^ 2 - 2 * t * |φ z|)) + ∫ _ in K, t ^ 2 :=
      integral_add (hi2.sub (hi1.const_mul _)) hc
    rw [h2, h3, integral_sub hi2 (hi1.const_mul _),
      integral_const_mul, setIntegral_const, e1, e2, smul_eq_mul] at h1
    have : volume.real K = V := rfl
    rw [this] at h1
    linarith
  have h3 : A ^ 2 ≤ V * B := by
    rcases hV0.eq_or_lt with h | h
    · by_contra hn
      have hA' : 0 < A := lt_of_le_of_ne hA fun e => hn (by rw [← e, ← h]; norm_num)
      have := key ((B + 1) / (2 * A))
      rw [← h] at this
      have e : 2 * ((B + 1) / (2 * A)) * A = B + 1 := by field_simp
      rw [e] at this; linarith
    · have := key (A / V)
      have e : B - 2 * (A / V) * A + (A / V) ^ 2 * V = B - A ^ 2 / V := by field_simp; ring
      rw [e, sub_nonneg, div_le_iff₀ h] at this
      linarith
  have h4 : |∫ z, u z * φ z| ≤ C * A := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) ?_ (Eventually.of_forall fun z => ?_))
    · exact (hφc.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.abs).const_mul C
    · show |u z * φ z| ≤ C * |φ z|
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _)
  have h5 : (∫ z, u z * φ z) ^ 2 ≤ (C * A) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h6 := l2_le hs φ
  rw [N25_2.regular_apply hloc]
  calc (∫ z, u z * φ z) ^ 2 ≤ C ^ 2 * A ^ 2 := h5.trans (le_of_eq (mul_pow _ _ _))
    _ ≤ C ^ 2 * (V * B) := by gcongr
    _ ≤ (C ^ 2 * V + 1) * B := by nlinarith
    _ ≤ (C ^ 2 * V + 1) * IGBlueprint.sobolevSq s φ := by gcongr

/-- **Regularity of a field with a harmonic mean.** -/
theorem neg_smooth (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : InnerProductSpace.HarmonicOnNhd m U) :
    ∀ᵐ T ∂gffLaw U m, ∀ s : ℝ, 0 < s → NegSobolev s T := by
  have hc : ContDiffOn ℝ ∞ m U := fun x hx =>
    (HarmonicAt.analyticAt (hm x hx)).contDiffAt.contDiffWithinAt
  have hloc : LocallyIntegrableOn m (points U) :=
    hc.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hP := N25_2.isProbabilityMeasure_gffLaw hU hloc
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw hU hloc
  obtain ⟨ζ, hζ⟩ := N4_7Reg.exists_cutoffs U
  have he : regular U m = Distribution.ofFun U m volume ⊤ := by
    ext φ
    rw [N25_2.regular_apply hloc, Distribution.ofFun_apply hloc]
    simp only [smul_eq_mul, mul_comm]
  have h1 : ∀ᵐ T ∂gffLaw U m, ∀ i n : ℕ, negSobolevSq (1 / ((i : ℝ) + 1)) T (ζ n) < ⊤ := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    have h2 := aux11_sr1 hU hZ hm (ε := 1 / ((i : ℝ) + 1)) (by positivity) (ζ n)
    refine ae_lt_top (measurable_negSobolevSq _ (ζ n)) (ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h2))
    refine lintegral_congr fun T => ?_
    rw [← he, sub_add_cancel]
  filter_upwards [h1] with T hT s hs
  exact N4_7Reg.negSob_all hζ hT s hs

/-- **Uniqueness off a thin set.** -/
theorem law_off {κ ν : Measure HField} [IsFiniteMeasure κ] [IsFiniteMeasure ν] {K : Set ℂ}
    {T : HField → HField} (hTm : Measurable T)
    (hK : K ⊆ points hWin) (hKo : IsOpen (points hWin \ K)) (hd : dimH K < 2)
    (hμ : ∀ᵐ h ∂κ, ∀ s : ℝ, 0 < s → NegSobolev s (T h))
    (hν : ∀ᵐ T ∂ν, ∀ s : ℝ, 0 < s → NegSobolev s T)
    (hch : ∀ Φ : HTest, tsupport (Φ : ℂ → ℝ) ⊆ points hWin \ K →
      ∫ g, Complex.exp (Complex.I * (g Φ : ℂ)) ∂κ.map T = ∫ g, Complex.exp (Complex.I * (g Φ : ℂ)) ∂ν) :
    κ.map T = ν := by
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ dimH K < ENNReal.ofReal (2 - 2 * s) := by
    have hf : dimH K ≠ ⊤ := ne_top_of_lt hd
    set d := (dimH K).toReal with hd'
    have h0 : 0 ≤ d := ENNReal.toReal_nonneg
    have h2 : d < 2 := by
      have := (ENNReal.toReal_lt_toReal hf (by norm_num)).2 hd
      simpa using this
    refine ⟨(2 - d) / 4, by linarith, by linarith, ?_⟩
    rw [← ENNReal.ofReal_toReal hf, ← hd']
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨R, hR, hRe⟩ := n4_7.2 s hWin hs0 hs1
  set V := win (points hWin \ K) with hV
  have hVp : points V = points hWin \ K := hKo.interior_eq
  have hVH : V ≤ hWin := fun z hz => (hVp ▸ hz : z ∈ points hWin \ K).1
  have hr : Measurable (restrictField V : HField → Fld V) := N2_3R.measurable_restrictField hVH
  have hmk : Measurable fun T : Fld V => (⟨V, T⟩ : Patch) := by
    refine measurable_comap_iff.2 (measurable_const.prodMk (measurable_pi_iff.2 fun φ => ?_))
    by_cases h : tsupport φ ⊆ points V
    · have e : (fun T : Fld V => (⟨V, T⟩ : Patch).read φ) = fun T => T (asTest V φ) :=
        funext fun T => ite_eq_left h
      exact e ▸ N25_2.measurable_eval _
    · have e : (fun T : Fld V => (⟨V, T⟩ : Patch).read φ) = fun _ => 0 :=
        funext fun T => ite_eq_right h
      exact e ▸ measurable_const
  have hrec : ∀ {ρ : Measure HField} {L : HField → HField}, Measurable L →
      (∀ᵐ h ∂ρ, ∀ s : ℝ, 0 < s → NegSobolev s (L h)) →
      ρ.map L = ((ρ.map L).map (restrictField V)).map fun T => R ⟨V, T⟩ := fun {ρ L} hL hρ => by
    refine Eq.trans ?_ (Measure.map_map (hR.comp hmk) hr).symm
    refine Eq.trans ?_ (Measure.map_map ((hR.comp hmk).comp hr) hL).symm
    refine Measure.map_congr ?_
    filter_upwards [hρ] with h hh
    exact (hRe K hK hKo hs (L h) (hh s hs0)).symm
  have := Measure.isFiniteMeasure_map κ T
  have hEq : (κ.map T).map (restrictField V) = ν.map (restrictField V) := by
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun j => ?_
    have hf : Measurable fun g : Fld V =>
        Complex.exp (Complex.I * (g (InteractingSLE.Restart.ratComb V j) : ℂ)) :=
      N4_5ZR.measurable_cexp_apply _
    rw [integral_map hr.aemeasurable hf.aestronglyMeasurable,
      integral_map hr.aemeasurable hf.aestronglyMeasurable]
    simp only [N2_3R.restrictField_apply hVH]
    refine hch _ ?_
    have hval : ⇑(asTest hWin (InteractingSLE.Restart.ratComb V j)) =
        ⇑(InteractingSLE.Restart.ratComb V j) := by
      rw [N2_3R.asTest_eq hVH]; funext z
      simp [N2_3R.incl, TestFunction.monoCLM_apply, hVH]
    rw [hval, ← hVp]
    exact (InteractingSLE.Restart.ratComb V j).tsupport_subset
  have h2 := hrec measurable_id hν
  rw [Measure.map_id] at h2
  rw [hrec hTm hμ, hEq, ← h2]

end IGBlueprint.Lib.N9_5Fin
