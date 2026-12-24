import IGBlueprint.Lib.N4_5P
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# A cut-off near a compact set and a Poincaré inequality near a fat set

A smooth function equal to one near a compact set of the plane with gradient of size `C / δ`, and, for a function which
vanishes on a set meeting every small circle about points near the compact set, the bound of its square integral near the
compact set by `δ²` times its energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal Convolution

namespace IGBlueprint.PrintedIV

/-- A smooth cut-off at scale `δ` near a compact set. -/
lemma exists_wall_cutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Set ℂ) (δ : ℝ), 0 < δ → ∃ w : ℂ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧ (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
      (∀ z ∈ thickening δ G, w z = 1) ∧ (∀ z ∉ thickening (3 * δ) G, w z = 0) ∧
      ∀ z, ‖fderiv ℝ w z‖ ≤ C / δ := by
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set ρ : ℂ → ℝ := β.normed volume with hρ
  have hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρ1 : ContDiff ℝ 1 ρ := hρs.of_le (by exact_mod_cast le_top)
  have hdc : Continuous (fderiv ℝ ρ) := hρ1.continuous_fderiv one_ne_zero
  set C : ℝ := ∫ t, ‖fderiv ℝ ρ t‖ with hC
  refine ⟨C, integral_nonneg fun _ => norm_nonneg _, fun G δ hδ => ?_⟩
  set r : ℂ → ℝ := fun x => (δ ^ 2)⁻¹ * ρ (δ⁻¹ • x) with hr
  have hrs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r :=
    contDiff_const.mul (hρs.comp (contDiff_const_smul _))
  have hr1 : ContDiff ℝ 1 r := hrs.of_le (by exact_mod_cast le_top)
  have hrc : HasCompactSupport r :=
    (hρc.comp_smul (inv_ne_zero hδ.ne')).mul_left
  have hr0 : ∀ t, 0 ≤ r t := fun t => mul_nonneg (by positivity) (β.nonneg_normed _)
  have hrsupp : ∀ t, r t ≠ 0 → ‖t‖ < δ := by
    intro t ht
    have h : δ⁻¹ • t ∈ Function.support ρ := right_ne_zero_of_mul ht
    rw [hρ, β.support_normed_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
      inv_mul_lt_iff₀ hδ] at h
    simpa [β] using h
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hrint : ∫ t, r t = 1 := by
    simp only [hr]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ρ hδ.le, hfin,
      hρ, β.integral_normed, smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]
  set χ : ℂ → ℝ := (thickening (2 * δ) G).indicator (fun _ => 1) with hχ
  have hχm : Measurable χ := measurable_const.indicator isOpen_thickening.measurableSet
  have hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    by_cases h : z ∈ thickening (2 * δ) G <;> simp [hχ, h]
  have hχl : LocallyIntegrable χ volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator isOpen_thickening.measurableSet
  set w : ℂ → ℝ := r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] χ with hw
  have hwv : ∀ x, w x = ∫ t, r t * χ (x - t) := fun x => rfl
  have hint : ∀ x, Integrable fun t => r t * χ (x - t) := by
    intro x
    refine (hr1.continuous.integrable_of_hasCompactSupport hrc).mono'
      (hr1.continuous.aestronglyMeasurable.mul (hχm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hr0 t) (hχ01 _).1)]
    exact mul_le_of_le_one_right (hr0 t) (hχ01 _).2
  refine ⟨w, hrc.contDiff_convolution_left _ hrs hχl, fun z => ⟨?_, ?_⟩, fun z hz => ?_,
    fun z hz => ?_, fun z => ?_⟩
  · rw [hwv]
    exact integral_nonneg fun t => mul_nonneg (hr0 t) (hχ01 _).1
  · rw [hwv, ← hrint]
    exact integral_mono (hint z) (hr1.continuous.integrable_of_hasCompactSupport hrc)
      fun t => mul_le_of_le_one_right (hr0 t) (hχ01 _).2
  · rw [hwv, ← hrint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : r t = 0
    · simp [ht]
    have h1 := hrsupp t ht
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 hz
    have : z - t ∈ thickening (2 * δ) G := by
      refine mem_thickening_iff.2 ⟨y, hy, ?_⟩
      have h2 := dist_triangle (z - t) z y
      have h3 : dist (z - t) z = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith
    simp [hχ, this]
  · rw [hwv]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : r t = 0
    · simp [ht]
    have h1 := hrsupp t ht
    have : z - t ∉ thickening (2 * δ) G := by
      intro h
      obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 h
      refine hz (mem_thickening_iff.2 ⟨y, hy, ?_⟩)
      have h2 := dist_triangle z (z - t) y
      have h3 : dist z (z - t) = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel]
      linarith
    simp [hχ, this]
  · rw [(hrc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hr1 hχl z).fderiv]
    have hd : ∀ t, ‖fderiv ℝ r t‖ = (δ ^ 3)⁻¹ * ‖fderiv ℝ ρ (δ⁻¹ • t)‖ := by
      intro t
      have h1 : HasFDerivAt (fun x : ℂ => ρ (δ⁻¹ • x))
          ((fderiv ℝ ρ (δ⁻¹ • t)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ ℂ)) t :=
        ((hρ1.differentiable one_ne_zero _).hasFDerivAt).comp t ((hasFDerivAt_id t).const_smul δ⁻¹)
      have h2 : fderiv ℝ r t = (δ ^ 2)⁻¹ • (δ⁻¹ • fderiv ℝ ρ (δ⁻¹ • t)) := by
        rw [hr, (h1.const_mul ((δ ^ 2)⁻¹)).fderiv, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_id]
      rw [h2, norm_smul, norm_smul, norm_inv, norm_inv, norm_pow, Real.norm_of_nonneg hδ.le,
        ← mul_assoc, ← mul_inv, ← pow_succ]
    have hdi : Integrable fun t => ‖fderiv ℝ r t‖ :=
      ((hr1.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport (hrc.fderiv ℝ).norm
    have htot : ∫ t, ‖fderiv ℝ r t‖ = C / δ := by
      simp_rw [hd]
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun t => ‖fderiv ℝ ρ t‖) hδ.le, hfin, smul_eq_mul, ← hC]
      field_simp
    rw [← htot]
    refine norm_integral_le_of_norm_le hdi (Eventually.of_forall fun t => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖fderiv ℝ r t v * χ (z - t)‖ ≤ ‖fderiv ℝ r t‖ * ‖v‖
    rw [norm_mul, Real.norm_of_nonneg (hχ01 _).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hχ01 _).2).trans ((fderiv ℝ r t).le_opNorm v)

/-- Poincaré on a disc all of whose circles about the centre meet the zeros of `f`. -/
lemma disc_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℂ) {b : ℝ} (hb : 0 < b)
    (hz : ∀ r ∈ Ioc 0 b, ∃ z, ‖z - p‖ = r ∧ f z = 0) :
    ∫⁻ z in ball p b, ENNReal.ofReal (f z ^ 2) ≤
      ENNReal.ofReal (4 * π ^ 2 * b ^ 2) * ∫⁻ z in ball p b, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  set A : ℕ → Set ℂ := fun n => Lib.N4_5P.ann p (b / (n + 2)) b with hA
  have hmono : Monotone A := by
    intro m n hmn z hz
    refine ⟨le_trans ?_ hz.1, hz.2⟩
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
  have hsub : ball p b ⊆ (⋃ n, A n) ∪ {p} := by
    intro z hzb
    by_cases h : z = p
    · exact Or.inr h
    have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    obtain ⟨n, hn⟩ := exists_nat_gt (b / ‖z - p‖)
    refine Or.inl (mem_iUnion.2 ⟨n, ?_, (mem_ball_iff_norm.1 hzb).le⟩)
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ h0] at hn
    nlinarith
  have hcl : closedBall p b =ᵐ[volume] ball p b := by
    refine (ae_eq_set.2 ⟨?_, by rw [diff_eq_empty.2 ball_subset_closedBall, measure_empty]⟩)
    rw [closedBall_diff_ball]
    exact Measure.addHaar_sphere volume p b
  calc ∫⁻ z in ball p b, ENNReal.ofReal (f z ^ 2)
      ≤ ∫⁻ z in (⋃ n, A n) ∪ {p}, ENNReal.ofReal (f z ^ 2) := lintegral_mono_set hsub
    _ ≤ (∫⁻ z in ⋃ n, A n, ENNReal.ofReal (f z ^ 2)) + ∫⁻ z in ({p} : Set ℂ), ENNReal.ofReal (f z ^ 2) :=
        lintegral_union_le _ _ _
    _ = ⨆ n, ∫⁻ z in A n, ENNReal.ofReal (f z ^ 2) := by
        rw [setLIntegral_measure_zero _ _ (measure_singleton p), add_zero,
          setLIntegral_iUnion_of_directed _ hmono.directed_le]
    _ ≤ _ := by
        refine iSup_le fun n => ?_
        refine (Lib.N4_5P.circle_poincare hf p (a := b / (n + 2)) (b := b) (by positivity)
          fun r hr => hz r ⟨lt_of_lt_of_le (by positivity) hr.1, hr.2⟩).trans ?_
        refine mul_le_mul_right ?_ _
        rw [← setLIntegral_congr hcl]
        exact lintegral_mono_set fun z h => mem_closedBall_iff_norm.2 h.2

/-- The square integral near `G` of a function with zeros on all small circles about points near `G`. -/
lemma thick_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (G : Set ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ z ∈ thickening (3 * δ) G, ∃ p, dist p z < 4 * δ ∧
      ∀ r ∈ Ioc 0 (10 * δ), ∃ q, ‖q - p‖ = r ∧ f q = 0) :
    ∫⁻ x in thickening (3 * δ) G, ENNReal.ofReal (f x ^ 2) ≤
      ENNReal.ofReal (400 * π ^ 2 * 196 / 9 * δ ^ 2) *
        ∫⁻ x in thickening (17 * δ) G, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) := by
  set S := thickening (3 * δ) G with hS
  set T := thickening (17 * δ) G with hT
  have hSm : MeasurableSet S := isOpen_thickening.measurableSet
  have hTm : MeasurableSet T := isOpen_thickening.measurableSet
  set F : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x ^ 2) with hF
  set g : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) with hg
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hf.continuous.pow 2).measurable
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp ((hf.continuous_fderiv one_ne_zero).norm.pow 2).measurable
  have swap : ∀ (R : ℝ) (u : ℂ → ℝ≥0∞), Measurable u →
      ∫⁻ z in S, ∫⁻ x in ball z R, u x = ∫⁻ x, u x * volume (S ∩ ball x R) := by
    intro R u hu
    have hm : Measurable fun q : ℂ × ℂ => {q : ℂ × ℂ | dist q.2 q.1 < R}.indicator (fun q => u q.2) q :=
      (hu.comp measurable_snd).indicator
        (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    have e : ∀ z, ∫⁻ x in ball z R, u x =
        ∫⁻ x, {q : ℂ × ℂ | dist q.2 q.1 < R}.indicator (fun q => u q.2) (z, x) := by
      intro z
      rw [← lintegral_indicator measurableSet_ball]
      rfl
    simp_rw [e]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    have e2 : ∀ z, {q : ℂ × ℂ | dist q.2 q.1 < R}.indicator (fun q => u q.2) (z, x) =
        (ball x R).indicator (fun _ => u x) z := by
      intro z
      by_cases h : dist x z < R
      · rw [indicator_of_mem (show (z, x) ∈ {q : ℂ × ℂ | dist q.2 q.1 < R} from h),
          indicator_of_mem (mem_ball'.2 h)]
      · rw [indicator_of_notMem (show (z, x) ∉ {q : ℂ × ℂ | dist q.2 q.1 < R} from h),
          indicator_of_notMem (mt mem_ball'.1 h)]
    simp_rw [e2]
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
      Measure.restrict_apply measurableSet_ball, inter_comm]
  have hlocal : ∀ z ∈ S, ∫⁻ x in ball z (6 * δ), F x ≤
      ENNReal.ofReal (400 * π ^ 2 * δ ^ 2) * ∫⁻ x in ball z (14 * δ), g x := by
    intro z hzS
    obtain ⟨p, hp, hzero⟩ := hz z hzS
    have h1 : ball z (6 * δ) ⊆ ball p (10 * δ) := ball_subset_ball' (by rw [dist_comm]; linarith)
    have h2 : ball p (10 * δ) ⊆ ball z (14 * δ) := ball_subset_ball' (by linarith)
    refine (lintegral_mono_set h1).trans
      ((disc_poincare hf p (by positivity) hzero).trans ?_)
    rw [show 4 * π ^ 2 * (10 * δ) ^ 2 = 400 * π ^ 2 * δ ^ 2 by ring]
    exact mul_le_mul_right (lintegral_mono_set h2) _
  have hvol : ∀ (x : ℂ) (R : ℝ), 0 ≤ R → volume (ball x R) = ENNReal.ofReal (R ^ 2) * NNReal.pi := by
    intro x R hR
    rw [Complex.volume_ball, ENNReal.ofReal_pow hR]
  set c : ℝ≥0∞ := ENNReal.ofReal (δ ^ 2) * NNReal.pi with hc
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (by exact_mod_cast NNReal.pi_pos.ne')
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hlow : (∫⁻ x in S, F x) * (ENNReal.ofReal 9 * c) ≤ ∫⁻ z in S, ∫⁻ x in ball z (6 * δ), F x := by
    rw [swap _ F hFm, ← lintegral_mul_const _ hFm, ← lintegral_indicator hSm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ S
    swap
    · simp [hx]
    rw [indicator_of_mem hx]
    refine mul_le_mul_right ?_ _
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    have h1 : ball y (3 * δ) ⊆ S ∩ ball x (6 * δ) := by
      refine subset_inter (ball_subset_thickening hy _) (ball_subset_ball' ?_)
      rw [dist_comm]
      linarith
    refine le_trans (le_of_eq ?_) (measure_mono h1)
    rw [hvol y _ (by positivity), hc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
  have hup : ∫⁻ z in S, ∫⁻ x in ball z (14 * δ), g x ≤ (∫⁻ x in T, g x) * (ENNReal.ofReal 196 * c) := by
    rw [swap _ g hgm, ← lintegral_mul_const _ hgm, ← lintegral_indicator hTm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      refine mul_le_mul_right ((measure_mono inter_subset_right).trans (le_of_eq ?_)) _
      rw [hvol x _ (by positivity), hc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    · have : S ∩ ball x (14 * δ) = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz' => hx ?_
        obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 hz'.1
        refine mem_thickening_iff.2 ⟨y, hy, ?_⟩
        have h1 := dist_triangle x z y
        have h2 := mem_ball'.1 hz'.2
        linarith
      simp [this]
  have key : (∫⁻ x in S, F x) * (ENNReal.ofReal 9 * c) ≤
      ENNReal.ofReal (400 * π ^ 2 * δ ^ 2) * ((∫⁻ x in T, g x) * (ENNReal.ofReal 196 * c)) := by
    have h1 : ∫⁻ z in S, ∫⁻ x in ball z (6 * δ), F x ≤
        ∫⁻ z in S, ENNReal.ofReal (400 * π ^ 2 * δ ^ 2) * ∫⁻ x in ball z (14 * δ), g x :=
      lintegral_mono_ae ((ae_restrict_iff' hSm).2 (Eventually.of_forall hlocal))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    exact hlow.trans (h1.trans (mul_le_mul_right hup _))
  have e : ENNReal.ofReal (400 * π ^ 2 * δ ^ 2) * ((∫⁻ x in T, g x) * (ENNReal.ofReal 196 * c)) =
      (ENNReal.ofReal (400 * π ^ 2 * 196 / 9 * δ ^ 2) * ∫⁻ x in T, g x) * (ENNReal.ofReal 9 * c) := by
    have h : ENNReal.ofReal (400 * π ^ 2 * 196 / 9 * δ ^ 2) * ENNReal.ofReal 9 =
        ENNReal.ofReal (400 * π ^ 2 * δ ^ 2) * ENNReal.ofReal 196 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    calc _ = (ENNReal.ofReal (400 * π ^ 2 * δ ^ 2) * ENNReal.ofReal 196) * (∫⁻ x in T, g x) * c := by ring
      _ = _ := by rw [← h]; ring
  rw [e] at key
  exact (ENNReal.mul_le_mul_iff_left (mul_ne_zero (ENNReal.ofReal_pos.2 (by norm_num)).ne' hc0)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hct)).1 key

end IGBlueprint.PrintedIV
