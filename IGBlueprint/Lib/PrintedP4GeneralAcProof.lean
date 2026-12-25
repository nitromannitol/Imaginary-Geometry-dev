import IGBlueprint.Lib.PrintedP4GeneralAc
import IGBlueprint.Lib.N2_3Patch

/-!
# The two fields are equivalent near the good part of the boundary: Cameron-Martin and assembly
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real RealInnerProductSpace
open InnerProductSpace QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint

namespace IGBlueprint.PrintedIV.General

/-! ### Cut-off in energy of a function which vanishes on the real line -/

lemma integrable_grad_sq {k : ℂ → ℝ} (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) (D : Set ℂ) :
    IntegrableOn (fun z => ‖fderiv ℝ k z‖ ^ 2) D := by
  have h1 : Continuous fun z => ‖fderiv ℝ k z‖ ^ 2 := (hk.continuous_fderiv one_ne_zero).norm.pow 2
  have h2 : HasCompactSupport fun z => ‖fderiv ℝ k z‖ ^ 2 := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ).isCompact fun z hz => ?_
    refine subset_tsupport _ (Function.mem_support.2 fun h0 => Function.mem_support.1 hz ?_)
    rw [h0, norm_zero, zero_pow two_ne_zero]
  exact (h1.integrable_of_hasCompactSupport h2).integrableOn

lemma exists_deriv_bound : ∃ M ≥ (0 : ℝ), ∀ t, |deriv Real.smoothTransition t| ≤ M ∧
    (deriv Real.smoothTransition t ≠ 0 → t ∈ Icc (0 : ℝ) 1) := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have h0 : ∀ t, t ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition t = 0 := by
    intro t ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using Real.smoothTransition.one_of_one_le hs.le
      rw [this.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun t => ⟨?_, fun h => by_contra fun ht => h (h0 t ht)⟩⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hM t ht
  · rwa [h0 t ht, abs_zero]

lemma cutoff_approx {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (h0 : ∀ x : ℝ, f x = 0) :
    ∃ g : ℕ → ℂ → ℝ, (∀ n, g n ∈ zeroSpace H) ∧
      Tendsto (fun n => gradFeat H (g n)) atTop (𝓝 (gradFeat H f)) ∧
      ∀ j : ℂ → ℝ, tsupport j ⊆ H → Continuous j → HasCompactSupport j →
        Tendsto (fun n => ∫ z, g n z * j z) atTop (𝓝 (∫ z, f z * j z)) := by
  set η : ℕ → ℂ → ℝ := fun n z => Real.smoothTransition (((n : ℝ) + 1) * z.im - 1) with hη
  set g : ℕ → ℂ → ℝ := fun n z => f z * η n z with hg
  have hηs : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η n) := fun n =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul imCLM.contDiff).sub contDiff_const)
  have hgs : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g n) := fun n => hf.mul (hηs n)
  have hgc : ∀ n, HasCompactSupport (g n) := fun n => hfc.mul_right
  have h1le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hg0 : ∀ n, g n ∈ zeroSpace H := by
    intro n
    refine ⟨hgs n, hgc n, ?_⟩
    have hsub : tsupport (g n) ⊆ {z | 1 ≤ ((n : ℝ) + 1) * z.im} := by
      refine closure_minimal (fun z hz => ?_)
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
      by_contra h
      rw [mem_setOf_eq, not_le] at h
      refine hz (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_))
      linarith
    intro z hz
    have h := hsub hz
    rw [mem_setOf_eq] at h
    exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos h) (by positivity)
  have hev : ∀ z ∈ H, ∀ᶠ n : ℕ in atTop, ∀ᶠ w in 𝓝 z, g n w = f w := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * z.im) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hz'
    filter_upwards [hlim.eventually_gt_atTop 2] with n hn
    have : ∀ᶠ w in 𝓝 z, 2 < ((n : ℝ) + 1) * w.im :=
      (continuous_const.mul Complex.continuous_im).continuousAt.eventually_const_lt hn
    filter_upwards [this] with w hw
    have h1 : η n w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [hg, h1, mul_one]
  have hf1 : ContDiff ℝ 1 f := hf.of_le h1le
  have hg1 : ∀ n, ContDiff ℝ 1 (g n) := fun n => (hgs n).of_le h1le
  have hk1 : ∀ n, ContDiff ℝ 1 (g n - f) := fun n => (hg1 n).sub hf1
  have hkc : ∀ n, HasCompactSupport (g n - f) := fun n => (hgc n).sub hfc
  obtain ⟨L, hL⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf1.continuous_fderiv one_ne_zero)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hfim : ∀ z : ℂ, |f z| ≤ L * |z.im| := by
    intro z
    have h := (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hf1.differentiable one_ne_zero) x) (fun x _ => hL x) (mem_univ (z.re : ℂ))
      (mem_univ z)
    rw [h0, sub_zero, Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    have e : z - (z.re : ℂ) = (z.im : ℂ) * I := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [e, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bound
  set B : ℝ := 2 * L * M + L with hB
  have hbound : ∀ n z, ‖fderiv ℝ (g n - f) z‖ ≤ B := by
    intro n z
    set t : ℝ := ((n : ℝ) + 1) * z.im - 1 with ht
    have hin : HasFDerivAt (fun w : ℂ => ((n : ℝ) + 1) * w.im - 1) (((n : ℝ) + 1) • imCLM) z :=
      (imCLM.hasFDerivAt.const_mul ((n : ℝ) + 1)).sub_const 1
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    have he0 := HasDerivAt.comp_hasFDerivAt z hst hin
    have he : HasFDerivAt (fun w => η n w - 1)
        (deriv Real.smoothTransition t • (((n : ℝ) + 1) • imCLM)) z := he0.sub_const 1
    have hp : HasFDerivAt (fun w => f w * (η n w - 1))
        (f z • (deriv Real.smoothTransition t • (((n : ℝ) + 1) • imCLM)) + (η n z - 1) • fderiv ℝ f z) z :=
      ((hf1.differentiable one_ne_zero) z).hasFDerivAt.mul he
    have e : g n - f = fun w => f w * (η n w - 1) := by
      funext w; simp only [Pi.sub_apply, hg]; ring
    rw [e, show fderiv ℝ (fun w => f w * (η n w - 1)) z = _ from hp.fderiv]
    have h1 : ‖f z • (deriv Real.smoothTransition t • (((n : ℝ) + 1) • imCLM))‖ ≤ 2 * L * M := by
      rw [norm_smul, norm_smul, norm_smul, imCLM_norm, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      by_cases hd : deriv Real.smoothTransition t = 0
      · rw [hd, abs_zero, zero_mul, mul_zero]; positivity
      have hmem := (hM t).2 hd
      rw [mem_Icc, ht] at hmem
      have hy : 0 < z.im :=
        pos_of_mul_pos_right (by linarith [hmem.1] : (0 : ℝ) < ((n : ℝ) + 1) * z.im) (by positivity)
      have h2 := hfim z
      rw [abs_of_pos hy] at h2
      calc |f z| * (|deriv Real.smoothTransition t| * ((n : ℝ) + 1))
          ≤ (L * z.im) * (M * ((n : ℝ) + 1)) := by
            refine mul_le_mul h2 (mul_le_mul_of_nonneg_right (hM t).1 (by positivity))
              (by positivity) (by positivity)
        _ = L * M * (((n : ℝ) + 1) * z.im) := by ring
        _ ≤ L * M * 2 := mul_le_mul_of_nonneg_left (by linarith [hmem.2]) (by positivity)
        _ = 2 * L * M := by ring
    have h2 : ‖(η n z - 1) • fderiv ℝ f z‖ ≤ L := by
      rw [norm_smul, Real.norm_eq_abs]
      have ha : |η n z - 1| ≤ 1 := by
        rw [abs_le]
        have h3 := Real.smoothTransition.nonneg t
        have h4 := Real.smoothTransition.le_one t
        have e' : η n z = Real.smoothTransition t := rfl
        rw [e']
        constructor <;> linarith
      exact (mul_le_mul ha (hL z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hE : Tendsto (fun n => ∫ z in H, ‖fderiv ℝ (g n - f) z‖ ^ 2) atTop (𝓝 0) := by
    have hHm : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict H)
      (F := fun n z => ‖fderiv ℝ (g n - f) z‖ ^ 2) (f := fun _ => (0 : ℝ))
      ((tsupport f).indicator fun _ => B ^ 2)
      (fun n => (((hk1 n).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
      (((integrableOn_const hfc.isCompact.measure_lt_top.ne).integrable_indicator
        (isClosed_tsupport f).measurableSet).restrict) (fun n => Eventually.of_forall fun z => ?_) ?_
    · simpa using h
    · rw [Real.norm_of_nonneg (by positivity)]
      by_cases hz : z ∈ tsupport f
      · rw [indicator_of_mem hz]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound n z) 2
      rw [indicator_of_notMem hz]
      have : g n - f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        have hw' : f w = 0 := hw
        simp [hg, hw']
      rw [this.fderiv_eq]
      simp
    · filter_upwards [ae_restrict_mem hHm] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev z hz] with n hn
      have : g n - f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hn] with w hw
        simp [hw]
      rw [this.fderiv_eq]
      simp
  have hsum : ∀ n, gradFeat H (g n) = gradFeat H (g n - f) + gradFeat H f := by
    intro n
    have a := memLp_gradVal (D := H) (hk1 n) (integrable_grad_sq (hk1 n) (hkc n) H)
    have c := memLp_gradVal (D := H) hf1 (integrable_grad_sq hf1 hfc H)
    have d := memLp_gradVal (D := H) (hg1 n) (integrable_grad_sq (hg1 n) (hgc n) H)
    rw [gradFeat, gradFeat, gradFeat, dif_pos a, dif_pos c, dif_pos d, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun p => ?_)
    rw [← gradVal_add (hk1 n) hf1, sub_add_cancel]
  have hz : Tendsto (fun n => gradFeat H (g n - f)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ‖gradFeat H (g n - f)‖ ^ 2) atTop (𝓝 0) := by
      have e : (fun n => ‖gradFeat H (g n - f)‖ ^ 2)
          = fun n => (2 * π)⁻¹ * ∫ z in H, ‖fderiv ℝ (g n - f) z‖ ^ 2 := funext fun n =>
        norm_gradFeat_sq (hk1 n) (integrable_grad_sq (hk1 n) (hkc n) H)
      rw [e]
      simpa using hE.const_mul (2 * π)⁻¹
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
  refine ⟨g, hg0, ?_, fun j hj hjc hjs => ?_⟩
  · have := hz.add_const (gradFeat H f)
    rw [zero_add] at this
    exact this.congr fun n => (hsum n).symm
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z * j z‖)
    (fun n => ((hgs n).continuous.mul hjc).aestronglyMeasurable)
    ((hf.continuous.mul hjc).integrable_of_hasCompactSupport hfc.mul_right).norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · have h1 : ‖η n z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have e : g n z * j z = η n z * (f z * j z) := by
      show f z * η n z * j z = η n z * (f z * j z)
      ring
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  by_cases hjz : j z = 0
  · simp [hjz]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev z (hj (subset_tsupport _ hjz))] with n hn
  rw [hn.self_of_nhds]

/-! ### Shifts of the field -/

lemma hWin_adm' : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl

lemma integrable_mul_test {m : ℂ → ℝ} (hm : LocallyIntegrableOn m H) (φ : HTest) :
    Integrable fun z => m z * φ z := by
  have h : IntegrableOn (fun z => m z * φ z) (tsupport φ) :=
    (hm.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact).mul_continuousOn
      φ.continuous.continuousOn φ.hasCompactSupport.isCompact
  exact (integrableOn_iff_integrable_of_support_subset
    fun z hz => subset_tsupport _ (right_ne_zero_of_mul (Function.mem_support.1 hz))).1 h

/-- Adding a function to the mean is adding it to the field. -/
lemma gffLaw_add {m r : ℂ → ℝ} (hm : LocallyIntegrableOn m H) (hr : LocallyIntegrableOn r H) :
    (gffLaw hWin m).map (fun ω => ω + regular hWin r) = gffLaw hWin (fun z => m z + r z) := by
  have hG := Lib.N25_2.gff_gffLaw hWin_adm' (m := m) hm
  refine Lib.N22_1Weight.gff_map_adm (m := fun z => m z + r z) hWin_adm' (hm.add hr)
    ⟨hG.1, Lib.N25_2.measurable_add_fld _, ?_⟩
  have e : (fun (φ : HTest) (ω : HField) => (ω + regular hWin r) φ - ∫ z, (m z + r z) * φ z)
      = fun φ ω => ω φ - ∫ z, m z * φ z := by
    funext φ ω
    have h1 : (ω + regular hWin r) φ = ω φ + regular hWin r φ := rfl
    have h2 : ∫ z, (m z + r z) * φ z = (∫ z, m z * φ z) + ∫ z, r z * φ z := by
      simp only [add_mul]
      exact integral_add (integrable_mul_test hm φ) (integrable_mul_test hr φ)
    rw [h1, h2, Lib.N25_2.regular_apply (W := hWin) hr]
    ring
  rw [e]
  exact hG.2.2

lemma ac_of_eval {μ ν : Measure HField}
    (h : μ.map (fun ω (j : HTest) => ω j) ≪ ν.map (fun ω (j : HTest) => ω j)) : μ ≪ ν := by
  have hΦ : Measurable fun (ω : HField) (j : HTest) => ω j :=
    measurable_pi_iff.2 fun j => measurable_distOn_apply j
  refine Measure.AbsolutelyContinuous.mk fun s hs hν => ?_
  have hs' : MeasurableSet[MeasurableSpace.comap (fun (T : HField) (j : ℕ × ℕ) => T (distGen hWin j))
      MeasurableSpace.pi] s := by
    rw [← distOn_measurableSpace_eq_comap]; exact hs
  obtain ⟨B, hB, rfl⟩ := hs'
  have hπ : Measurable fun (x : HTest → ℝ) (j : ℕ × ℕ) => x (distGen hWin j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have e : (fun (T : HField) (j : ℕ × ℕ) => T (distGen hWin j)) ⁻¹' B
      = (fun (ω : HField) (j : HTest) => ω j) ⁻¹'
        ((fun (x : HTest → ℝ) (j : ℕ × ℕ) => x (distGen hWin j)) ⁻¹' B) := rfl
  rw [e] at hν ⊢
  rw [← Measure.map_apply hΦ (hπ hB)] at hν ⊢
  exact h hν

/-- Cameron-Martin, both directions, for a shift which vanishes on the real line. -/
lemma fields_equiv {m f : ℂ → ℝ} (hm : LocallyIntegrableOn m H)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) (h0 : ∀ x : ℝ, f x = 0) :
    gffLaw hWin (fun z => m z + f z) ≪ gffLaw hWin m ∧
      gffLaw hWin m ≪ gffLaw hWin (fun z => m z + f z) := by
  set P := gffLaw hWin m with hPdef
  have hfl : LocallyIntegrableOn f H := hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hG := Lib.N25_2.gff_gffLaw hWin_adm' (m := m) hm
  have hP : IsProbabilityMeasure P := hG.1
  set X : HTest → HField → ℝ := fun φ ω => ω φ - ∫ z, m z * φ z with hXdef
  have hX : IsZBGFFProcess hWin X P := hG.2.2
  obtain ⟨g, hg, hgrad, hpair⟩ := cutoff_approx hf hfc h0
  set ψ : ℕ → HTest := fun n => cmTestOn (⟨g n, hg n⟩ : zsSub (hWin : Set ℂ)) with hψ
  set σ : ℕ → HTest →₀ ℝ := fun n => Finsupp.single (ψ n) 1 with hσ
  have hcomb : ∀ n, QuantumZipper.CameronMartin.comb X (σ n) = X (ψ n) := fun n => by
    funext ω
    simp [QuantumZipper.CameronMartin.comb, hσ, Finsupp.support_single_ne_zero _ one_ne_zero]
  have hcov : ∀ n k, cov[X (ψ n), X (ψ k); P] = ⟪gradFeat H (g n), gradFeat H (g k)⟫ := by
    intro n k
    refine (hX.covariance_eq (ψ n) (ψ k)).trans ?_
    refine (Lib.N26_1Fin.greenCov_eq hWin_adm' le_rfl (ψ n) (ψ k)).trans ?_
    have a := Lib.N26_1Fin.ambientRiesz_lap hWin_adm' le_rfl (⟨g n, hg n⟩ : zsSub (hWin : Set ℂ))
    have c := Lib.N26_1Fin.ambientRiesz_lap hWin_adm' le_rfl (⟨g k, hg k⟩ : zsSub (hWin : Set ℂ))
    exact congrArg₂ (fun x y => ⟪x, y⟫) a c
  have hc : Tendsto (fun p : ℕ × ℕ => cov[QuantumZipper.CameronMartin.comb X (σ p.1),
      QuantumZipper.CameronMartin.comb X (σ p.2); P]) atTop (𝓝 ⟪gradFeat H f, gradFeat H f⟫) := by
    simp only [hcomb, hcov]
    rw [← prod_atTop_atTop_eq]
    exact (hgrad.comp tendsto_fst).inner (hgrad.comp tendsto_snd)
  have hm' : ∀ j : HTest, Tendsto (fun n => QuantumZipper.CameronMartin.covShift X P (σ n) j) atTop
      (𝓝 (∫ z, f z * j z)) := by
    intro j
    have e : ∀ n, QuantumZipper.CameronMartin.covShift X P (σ n) j = ∫ z, g n z * j z := fun n => by
      have h1 : QuantumZipper.CameronMartin.covShift X P (σ n) j = cov[X j, X (ψ n); P] := by
        simp [QuantumZipper.CameronMartin.covShift, QuantumZipper.CameronMartin.covK, hσ,
          Finsupp.support_single_ne_zero _ one_ne_zero]
      have h2 : ⇑(ψ n) = negLap (g n) := Lib.N26_1Fin.coe_cmTestOn (U := hWin) _
      rw [h1, covariance_comm]
      refine (hX.covariance_eq (ψ n) j).trans ?_
      rw [h2]
      exact Lib.N26_1Fin.greenCov_lap hWin_adm' le_rfl (hg n) j
    simp only [e]
    exact hpair j j.tsupport_subset j.continuous j.hasCompactSupport
  have h := Lib.GaussCM.map_shift_equiv hX.gaussian hX.measurable hX.centered σ _
    (fun j : HTest => ∫ z, f z * j z) hc hm'
  set c : HTest → ℝ := fun j => ∫ z, m z * j z with hcdef
  have hT : Measurable fun x : HTest → ℝ => x + c := measurable_id.add_const c
  have hΦ : Measurable fun (ω : HField) (j : HTest) => ω j :=
    measurable_pi_iff.2 fun j => measurable_distOn_apply j
  have hXm : Measurable fun ω (j : HTest) => X j ω := measurable_pi_iff.2 hX.measurable
  have hXm' : Measurable fun ω (j : HTest) => X j ω + ∫ z, f z * j z :=
    measurable_pi_iff.2 fun j => (hX.measurable j).add_const _
  have e0 : P.map (fun ω (j : HTest) => ω j)
      = (P.map fun ω (j : HTest) => X j ω).map (fun x => x + c) := by
    rw [Measure.map_map hT hXm]
    congr 1
    funext ω j
    simp [hXdef, hcdef]
  have e1 : (gffLaw hWin fun z => m z + f z).map (fun ω (j : HTest) => ω j)
      = (P.map fun ω (j : HTest) => X j ω + ∫ z, f z * j z).map (fun x => x + c) := by
    rw [← gffLaw_add hm hfl, Measure.map_map hΦ (Lib.N25_2.measurable_add_fld _),
      Measure.map_map hT hXm']
    congr 1
    funext ω j
    have h1 : (ω + regular hWin f) j = ω j + regular hWin f j := rfl
    simp only [Function.comp_apply, Pi.add_apply, hXdef, hcdef, h1,
      Lib.N25_2.regular_apply (W := hWin) hfl]
    ring
  refine ⟨ac_of_eval ?_, ac_of_eval ?_⟩
  · rw [e0, e1]; exact h.1.map hT
  · rw [e0, e1]; exact h.2.map hT

/-- The law of the restricted field depends only on the mean in the window. -/
lemma map_restrict_congr {W : Window} (hW : W ≤ hWin) {m m' : ℂ → ℝ} (hm : LocallyIntegrableOn m H)
    (hm' : LocallyIntegrableOn m' H) (he : EqOn m m' (points W)) :
    (gffLaw hWin m').map (restrictField W) = (gffLaw hWin m).map (restrictField W) := by
  set r : ℂ → ℝ := fun z => m' z - m z with hr
  have hrl : LocallyIntegrableOn r H := hm'.sub hm
  have e : m' = fun z => m z + r z := by funext z; simp [hr]
  rw [e, ← gffLaw_add hm hrl, Measure.map_map (Lib.N2_3R.measurable_restrictField hW)
    (Lib.N25_2.measurable_add_fld _)]
  congr 1
  funext ω
  refine DFunLike.ext _ _ fun φ => ?_
  have hφ : tsupport φ ⊆ points hWin := φ.tsupport_subset.trans hW
  rw [Function.comp_apply, Lib.N2_3R.restrictField_apply hW, Lib.N2_3R.restrictField_apply hW]
  have h1 : (ω + regular hWin r) (asTest hWin φ) = ω (asTest hWin φ) + regular hWin r (asTest hWin φ) :=
    rfl
  have h2 : ∀ z, r z * (asTest hWin (φ : ℂ → ℝ)) z = 0 := by
    intro z
    rw [show ⇑(asTest hWin (φ : ℂ → ℝ)) = ⇑φ from Lib.N2_3.coe_asTest φ hφ]
    by_cases hz : z ∈ points W
    · simp [hr, he hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]
  rw [h1, Lib.N25_2.regular_apply (W := hWin) hrl]
  simp only [h2, integral_zero, add_zero]

/-- The missing lemma: near the boundary where the data agree, the two fields are mutually absolutely
continuous. -/
theorem local_data_ac (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ)
    (hd : NearData g S u b V) :
    (gffLaw hWin u).map (restrictField (win V hd.open_)) ≪ b.law.map (restrictField (win V hd.open_)) ∧
    b.law.map (restrictField (win V hd.open_)) ≪ (gffLaw hWin u).map (restrictField (win V hd.open_)) := by
  have hu := hd.mean
  have hb := Lib.N42_1WordField.steps_mean_spec hd.valid
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨C₁, h1⟩ := hu.2.1
  obtain ⟨C₂, h2⟩ := hb.2.1
  obtain ⟨N, hN, hVN, hNg⟩ := hd.near
  have hdh : HarmonicOnNhd (fun z => u z - b.mean z) H := fun z hz => (hu.1 z hz).sub (hb.1 z hz)
  have hdC : ∀ z ∈ H, |u z - b.mean z| ≤ C₁ + C₂ := fun z hz =>
    (abs_sub _ _).trans (add_le_add (h1 z hz) (h2 z hz))
  have hE : (S ∪ (b.changes : Set ℝ)).Countable := hd.countable.union b.changes.countable_toSet
  have he : ∀ x ∉ S ∪ (b.changes : Set ℝ), Tendsto (fun z => u z - b.mean z) (𝓝[H] (x : ℂ))
      (𝓝 (g x - b.value x)) := fun x hx => by
    rw [mem_union, not_or] at hx
    exact (hu.2.2 x hx.1).sub (hb.2.2 x hx.2)
  obtain ⟨f, hf, hfc, hf0, hfV⟩ := exists_shift hdh hdC hE (e := fun x => g x - b.value x) he hN
    (fun x hx => sub_eq_zero.2 (hNg x hx)) hd.isBounded hVN
  have hloc : ∀ v : ℂ → ℝ, HarmonicOnNhd v H → LocallyIntegrableOn v H := fun v hv =>
    ContinuousOn.locallyIntegrableOn (fun z hz => (hv z hz).1.continuousAt.continuousWithinAt)
      hHo.measurableSet
  have hbl := hloc _ hb.1
  have hul := hloc _ hu.1
  have hfl : LocallyIntegrableOn f H := hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hW : win V hd.open_ ≤ hWin := inf_le_right
  have hmf : LocallyIntegrableOn (fun z => b.mean z + f z) H := hbl.add hfl
  have hcongr : (gffLaw hWin u).map (restrictField (win V hd.open_))
      = (gffLaw hWin fun z => b.mean z + f z).map (restrictField (win V hd.open_)) := by
    refine map_restrict_congr hW hmf hul fun z hz => ?_
    have hz' : z ∈ V ∩ H := hz
    simp only [hfV hz']
    ring
  have heq := fields_equiv hbl hf hfc hf0
  have hr := Lib.N2_3R.measurable_restrictField hW
  change _ ≪ (gffLaw hWin b.mean).map _ ∧ (gffLaw hWin b.mean).map _ ≪ _
  rw [hcongr]
  exact ⟨heq.1.map hr, heq.2.map hr⟩

end IGBlueprint.PrintedIV.General
