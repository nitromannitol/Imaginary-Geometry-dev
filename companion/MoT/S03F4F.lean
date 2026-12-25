import MoT.S03F4E
import MoT.S03F4D

/-!
# F4, part F: `(h, f)_∇` for even test functions `f`, field with free boundary on the upper half: proof
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D V : Window}
  {SD : Submodule ℝ (Test D)} {C : LinearMap.BilinForm ℝ (Test D)}

theorem cut_sum (n : ℕ) (z : ℂ) : |cutIm n z + cutIm n (star z) - 1| ≤ 1 := by
  have h1 := cutIm_mem n z
  have h2 := cutIm_mem n (star z)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem cut_sum_lim {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n => cutIm n z + cutIm n (star z)) atTop (𝓝 1) := by
  have key : ∀ {w : ℂ}, w.im < 0 → ∀ n, cutIm n w = 0 := fun {w} hw n => cutIm_zero (by
    have : ((n : ℝ) + 1) * w.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw.le
    linarith)
  rcases lt_or_gt_of_ne hz with h | h
  · have h1 : 0 < (star z).im := by simpa using h
    simpa only [key h, zero_add] using cutIm_lim h1
  · have h1 : (star z).im < 0 := by simpa using h
    simpa only [key h1, add_zero] using cutIm_lim h

/-- Approximation of `χ/√2`, `χ` even and neutral, by even parts of neutral tests on the upper half. -/
theorem exists_approx (hs : MapsTo star (points D) (points D))
    (hV : points V = points D ∩ {z | 0 < z.im}) (hne : (points V).Nonempty) (χ : Test D)
    (h0 : ∫ z, χ z = 0) (he : ∀ z, χ (star z) = χ z) :
    ∃ (φ : ℕ → Test V) (M R : ℝ), (∀ n, φ n ∈ neutral V) ∧
      (∀ n z, |evenTest D (φ n) z - (√2)⁻¹ * χ z| ≤ M) ∧
      (∀ n z, R < ‖z‖ → evenTest D (φ n) z - (√2)⁻¹ * χ z = 0) ∧
      ∀ᵐ z, Tendsto (fun n => evenTest D (φ n) z - (√2)⁻¹ * χ z) atTop (𝓝 0) := by
  have hVD : V ≤ D := fun z hz => by
    have h1 : z ∈ points D ∩ {z | 0 < z.im} := hV ▸ hz
    exact h1.1
  set a : ℝ := (√2)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨b, hb⟩ := exists_unit hne
  set φ₀ : ℕ → Test V := cutTest hV χ with hφ₀
  have e0 : ∀ n z, evenTest D (φ₀ n) z = a * χ z * (cutIm n z + cutIm n (star z)) := fun n z => by
    rw [even_apply hs hVD]
    show a * (χ z * cutIm n z + χ (star z) * cutIm n (star z)) = _
    rw [he]; ring
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_bdd χ
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_bdd (evenTest D b)
  obtain ⟨R₁, -, hR₁⟩ := exists_ball χ
  obtain ⟨R₂, -, hR₂⟩ := exists_ball (evenTest D b)
  set m : ℕ → ℝ := fun n => ∫ z, φ₀ n z with hm
  have hmb : ∀ n, |m n| ≤ ∫ z, |χ z| := fun n => by
    refine abs_integral_le_integral_abs.trans (integral_mono (integrable_test _).abs
      (integrable_test _).abs fun z => ?_)
    show |χ z * cutIm n z| ≤ |χ z|
    rw [abs_mul, abs_of_nonneg (cutIm_mem n z).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (cutIm_mem n z).2
  have hml : Tendsto m atTop (𝓝 0) := by
    have h1 : ∀ n, a * (2 * m n) = ∫ z, a * χ z * (cutIm n z + cutIm n (star z)) := fun n => by
      rw [← integral_evenTest hs hVD]
      exact integral_congr_ae (Eventually.of_forall fun z => e0 n z)
    have h2 : Tendsto (fun n => ∫ z, a * χ z * (cutIm n z + cutIm n (star z))) atTop
        (𝓝 (∫ z, a * χ z * 1)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => 2 * (a * |χ z|)) (fun n => ?_)
        (((integrable_test χ).abs.const_mul a).const_mul 2) (fun n => ?_) ?_
      · exact ((continuous_const.mul χ.continuous).mul ((contDiff_cutIm n).continuous.add
          ((contDiff_cutIm n).continuous.comp continuous_star))).aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        have h3 := cut_sum n z
        rw [abs_le] at h3
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha0, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
      · filter_upwards [ae_im_ne] with z hz using (cut_sum_lim hz).const_mul _
    simp only [mul_one, integral_const_mul, h0, mul_zero] at h2
    have h4 := h2.const_mul (a⁻¹ / 2)
    rw [mul_zero] at h4
    refine h4.congr fun n => ?_
    rw [← h1 n]; field_simp
  have e1 : ∀ n z, evenTest D (φ₀ n - m n • b) z - a * χ z =
      a * χ z * (cutIm n z + cutIm n (star z) - 1) - m n * evenTest D b z := fun n z => by
    have h1 := e0 n z
    rw [even_apply hs hVD] at h1 ⊢
    rw [even_apply hs hVD]
    show (√2)⁻¹ * (φ₀ n z - m n * b z + (φ₀ n (star z) - m n * b (star z))) - _ = _
    linear_combination h1
  refine ⟨fun n => φ₀ n - m n • b, a * M₁ + (∫ z, |χ z|) * M₂, max R₁ R₂, fun n => ?_, fun n z => ?_,
    fun n z hz => ?_, ?_⟩
  · rw [mem_neutral]
    show ∫ z, (φ₀ n z - m n * b z) = 0
    rw [integral_sub (integrable_test _) ((integrable_test _).const_mul _), integral_const_mul, hb,
      mul_one]
    exact sub_self _
  · rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos ha0]
      calc a * |χ z| * _ ≤ a * |χ z| * 1 := mul_le_mul_of_nonneg_left (cut_sum n z) (by positivity)
        _ ≤ a * M₁ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hM₁ z) ha0.le
    · rw [abs_mul]
      exact mul_le_mul (hmb n) (hM₂ z) (abs_nonneg _) ((abs_nonneg _).trans (hmb n))
  · rw [e1, hR₁ z ((le_max_left _ _).trans_lt hz), hR₂ z ((le_max_right _ _).trans_lt hz)]
    ring
  · filter_upwards [ae_im_ne] with z hz
    simp only [e1]
    have h1 := (((cut_sum_lim hz).sub_const 1).const_mul (a * χ z)).sub
      (hml.mul_const (evenTest D b z))
    simpa using h1

/-- **The upper half.** `h` is a field on the upper half `V` of `D` with second moments
`C (even φ) (even φ)`; `f` an even test function on `D`. -/
theorem dir_half (B : Base D SD C) (hs : MapsTo star (points D) (points D))
    (hV : points V = points D ∩ {z | 0 < z.im}) (hne : (points V).Nonempty)
    {S : Submodule ℝ (Test V)} (hS : neutral V ≤ S) (hSe : ∀ φ ∈ S, evenTest D φ ∈ SD)
    {h : Ω → Fld V} (H : CG S P h)
    (hq : ∀ φ ∈ S, ∫ ω, h ω φ ^ 2 ∂P = C (evenTest D φ) (evenTest D φ)) {f : ℂ → ℝ}
    (hf : f ∈ evenSpace D) :
    ∃ X, IsDir S P h f X ∧ ∫ ω, X ω ^ 2 ∂P = gradE V (gradient f) := by
  have hVD : V ≤ D := fun z hz => by
    have h1 : z ∈ points D ∩ {z | 0 < z.im} := hV ▸ hz
    exact h1.1
  set F : zsSub (D : Set ℂ) := ⟨f, hf.1⟩ with hF
  set χ : Test D := cmTestOn F with hχ
  have hχS : χ ∈ SD := B.neu (cm_neutral F)
  set a : ℝ := (√2)⁻¹ with ha
  have ha2 : a * a = 1 / 2 := by
    rw [ha, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have ha3 : a * √2 = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨φ, M, R, hφ, hM, hR, hl⟩ := exists_approx hs hV hne χ (cm_neutral F) (cm_even hf)
  set ρ : ℕ → Test D := fun n => evenTest D (φ n) - a • χ with hρ
  have hρe : ∀ n z, ρ n z = evenTest D (φ n) z - a * χ z := fun n z => rfl
  have hρS : ∀ n, ρ n ∈ SD := fun n => SD.sub_mem (hSe _ (hS (hφ n))) (SD.smul_mem _ hχS)
  have hev : ∀ n, evenTest D (φ n) = a • χ + ρ n := fun n => by rw [hρ]; simp
  obtain ⟨s1, s2⟩ := B.small (l := atTop) ρ M R hM hR hρS hl
  have s3 := (B.small (l := (atTop : Filter (ℕ × ℕ))) (fun p => ρ p.1 - ρ p.2) (M + M) R
    (fun p z => (abs_sub _ _).trans (add_le_add (hM _ _) (hM _ _)))
    (fun p z hz => by
      show ρ p.1 z - ρ p.2 z = 0
      rw [hρe, hρe, hR _ z hz, hR _ z hz, sub_zero])
    (fun p => SD.sub_mem (hρS _) (hρS _)) (by
      filter_upwards [hl] with z hz
      have h1 := (hz.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))).sub
        (hz.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop)))
      rw [prod_atTop_atTop_eq, sub_zero] at h1
      exact h1)).1
  refine dir_of_tests H (fun n => hS (hφ n)) ?_ (fun ψ hψ => ?_) ?_
  · refine s3.congr fun p => ?_
    have h1 := hq _ (S.sub_mem (hS (hφ p.1)) (hS (hφ p.2)))
    simp only [map_sub] at h1
    simp only [map_sub, LinearMap.sub_apply]
    rw [h1, even_sub hs hVD, hev, hev]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    ring
  · have h1 := (s2 _ (hSe ψ hψ)).const_add (a * C χ (evenTest D ψ))
    rw [add_zero, B.lap F _ (hSe ψ hψ), int_even hs hVD hf.2 hf.1.1.continuous, ← mul_assoc, ha3,
      one_mul] at h1
    refine h1.congr fun n => ?_
    rw [cov_of_sq H B.symm (even_add hs hVD) hq (hS (hφ n)) hψ, hev, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, B.lap F _ (hSe ψ hψ),
      int_even hs hVD hf.2 hf.1.1.continuous, ← mul_assoc, ha3, one_mul]
  · have h1 := (((s2 _ hχS).const_mul (2 * a)).add s1).const_add (a * a * C χ χ)
    have hg : MemLp (gradient f) 2 (volume.restrict (points D)) := by
      refine (memLp_two_iff_integrable_sq_norm (measurable_gradient f).aestronglyMeasurable).2 ?_
      simp only [norm_gradient]
      exact (((hf.1.1.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
        ((HasCompactSupport.fderiv ℝ hf.1.2.1).mono fun z hz h => hz (by simp [h]))).integrableOn
    have e : a * a * C χ χ + (2 * a * 0 + 0) = gradE V (gradient f) := by
      rw [B.cm_self F, gradE_half hs hV hf.2 hg, ha2]; ring
    rw [e] at h1
    refine h1.congr fun n => ?_
    rw [hq _ (hS (hφ n)), hev]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [B.symm χ (ρ n)]
    ring

end MoT.S03F4
