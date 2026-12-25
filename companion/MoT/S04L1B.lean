import MoT.S04L1Def

/-!
# L1, part B: averages over directions in three dimensions

`dirInt G` is the integral of `G(direction)` over the sphere, in the coordinates `(θ, φ)`. Polar coordinates in space, and
`∫ e^{⟨ω, a⟩} dω = 4π sinh|a|/|a|`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

/-- The direction with polar angle `a.1` and azimuth `a.2`. -/
def dir (a : ℝ × ℝ) : ℝ × ℝ × ℝ := (Real.cos a.1, Real.sin a.1 * Real.cos a.2, Real.sin a.1 * Real.sin a.2)

/-- The range of the angles. -/
def angles : Set (ℝ × ℝ) := Ioo 0 π ×ˢ Ioo (-π) π

theorem measurableSet_angles : MeasurableSet angles := measurableSet_Ioo.prod measurableSet_Ioo

theorem continuous_dir : Continuous dir := by unfold dir; fun_prop

/-- The integral over the sphere. -/
def dirInt (G : ℝ × ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ a in angles, ENNReal.ofReal (Real.sin a.1) * G (dir a)

theorem lintegral_polar {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-π) π, ENNReal.ofReal r * f (r * Real.cos φ, r * Real.sin φ) := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod]
  · rfl
  · refine Measurable.aemeasurable ?_
    simp only [polarCoord_symm_apply, smul_eq_mul]
    exact (measurable_fst.ennreal_ofReal).mul (hf.comp (by fun_prop))

/-- Polar coordinates in the half-plane `r > 0`. -/
theorem lintegral_halfpolar {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), f (z, r) =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 π, ENNReal.ofReal y * f (y * Real.cos θ, y * Real.sin θ) := by
  have hg : Measurable ((univ ×ˢ Ioi (0 : ℝ)).indicator f : ℝ × ℝ → ℝ≥0∞) :=
    hf.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
  have h1 : ∫⁻ z, ∫⁻ r in Ioi (0 : ℝ), f (z, r) = ∫⁻ p, (univ ×ˢ Ioi (0 : ℝ)).indicator f p := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases h : 0 < r <;> simp [indicator, h]
  rw [h1, lintegral_polar hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  have hs : Ioo 0 π ⊆ Ioo (-π) π := Ioo_subset_Ioo_left (by linarith [Real.pi_pos])
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ => ?_
  by_cases h : θ ∈ Ioo 0 π
  · have : 0 < y * Real.sin θ := mul_pos hy (Real.sin_pos_of_mem_Ioo h)
    rw [indicator_of_mem h, indicator_of_mem (hs h), indicator_of_mem (by exact ⟨mem_univ _, this⟩)]
  · rw [indicator_of_notMem h]
    by_cases h' : θ ∈ Ioo (-π) π
    · have h2 : θ ≤ 0 := by
        by_contra h3
        exact h ⟨not_le.1 h3, h'.2⟩
      have h3 : ¬ 0 < y * Real.sin θ := by
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 h'.1.le
        nlinarith
      simp [indicator, h3]
    · rw [indicator_of_notMem h']

theorem dirInt_eq {G : ℝ × ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    dirInt G = ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (Real.sin θ) * ∫⁻ φ in Ioo (-π) π, G (dir (θ, φ)) := by
  have hm : Measurable fun a : ℝ × ℝ => ENNReal.ofReal (Real.sin a.1) * G (dir a) :=
    (by fun_prop : Measurable fun a : ℝ × ℝ => ENNReal.ofReal (Real.sin a.1)).mul (hG.comp continuous_dir.measurable)
  rw [dirInt, angles, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have h2 : Measurable fun φ : ℝ => G (dir (θ, φ)) :=
    (hG.comp continuous_dir.measurable).comp measurable_prodMk_left
  exact lintegral_const_mul (ENNReal.ofReal (Real.sin θ)) h2

/-- The integral over the circle of radius `q.2` at height `q.1`. -/
def circ (f : ℝ × ℝ × ℝ → ℝ≥0∞) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ φ in Ioo (-π) π, f (q.1, q.2 * Real.cos φ, q.2 * Real.sin φ)

theorem measurable_circ {f : ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (circ f) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.1.2 * Real.cos q.2, q.1.2 * Real.sin q.2) :=
    hf.comp (by fun_prop)
  exact hm.lintegral_prod_right'

/-- Polar coordinates in space. -/
theorem lintegral_spherical {f : ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2) * dirInt fun e => f (y • e) := by
  have h1 : ∀ z : ℝ, ∫⁻ p, f (z, p) = ∫⁻ r in Ioi (0 : ℝ), (fun q : ℝ × ℝ => ENNReal.ofReal q.2 * circ f q) (z, r) := by
    intro z
    have h0 : Measurable fun p : ℝ × ℝ => f (z, p) := hf.comp measurable_prodMk_left
    rw [lintegral_polar h0]
    refine lintegral_congr fun r => ?_
    have h2 : Measurable fun φ : ℝ => f (z, r * Real.cos φ, r * Real.sin φ) := hf.comp (by fun_prop)
    exact lintegral_const_mul (ENNReal.ofReal r) h2
  have hF : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2 * circ f q :=
    measurable_snd.ennreal_ofReal.mul (measurable_circ hf)
  rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable, lintegral_congr h1, lintegral_halfpolar hF]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  have h3 : Measurable fun e : ℝ × ℝ × ℝ => f (y • e) := hf.comp (measurable_const_smul y)
  dsimp only
  rw [dirInt_eq h3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs := Real.sin_pos_of_mem_Ioo hθ
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  · congr 1; ring
  · refine lintegral_congr fun φ => ?_
    simp only [dir, Prod.smul_mk, smul_eq_mul, mul_assoc]

/-! ## The function `sinh r / r` -/

theorem shc_zero : shc 0 = 1 := by simp [shc]

theorem shc_eq {r : ℝ} (hr : r ≠ 0) : shc r = Real.sinh r / r := by
  have h : ∫ θ in (0 : ℝ)..π, Real.exp (r * Real.cos θ) * Real.sin θ = 2 * Real.sinh r / r := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) π, HasDerivAt (fun θ => -Real.exp (r * Real.cos θ) / r)
        (Real.exp (r * Real.cos θ) * Real.sin θ) θ := fun θ _ => by
      have := (((Real.hasDerivAt_cos θ).const_mul r).exp.neg).div_const r
      have he : -(Real.exp (r * Real.cos θ) * (r * -Real.sin θ)) / r = Real.exp (r * Real.cos θ) * Real.sin θ := by
        rw [div_eq_iff hr]; ring
      rw [he] at this
      exact this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _),
      Real.cos_pi, Real.cos_zero, Real.sinh_eq]
    field_simp
    ring_nf
  rw [shc, h]; ring

theorem shc_pos (r : ℝ) : 0 < shc r := by
  unfold shc
  refine div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun θ hθ => mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hθ)) Real.pi_pos) two_pos

theorem continuous_shc : Continuous shc := by
  unfold shc
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).div_const _

/-- The scalar product. -/
def dot (a z : ℝ × ℝ × ℝ) : ℝ := a.1 * z.1 + a.2.1 * z.2.1 + a.2.2 * z.2.2

/-- The norm. -/
def nrm (a : ℝ × ℝ × ℝ) : ℝ := √(a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2)

theorem dirInt_axis (r : ℝ) :
    dirInt (fun e => ENNReal.ofReal (Real.exp (r * e.1))) = ENNReal.ofReal (4 * π * shc r) := by
  have hm : Measurable fun a : ℝ × ℝ => ENNReal.ofReal (Real.sin a.1) * ENNReal.ofReal (Real.exp (r * (dir a).1)) := by
    unfold dir; fun_prop
  rw [dirInt, angles, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  simp only [dir, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  have hint : IntegrableOn (fun θ => Real.exp (r * Real.cos θ) * Real.sin θ * (π - -π)) (Ioo 0 π) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have h1 : ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (Real.sin θ) * ENNReal.ofReal (Real.exp (r * Real.cos θ)) *
      ENNReal.ofReal (π - -π) = ENNReal.ofReal (∫ θ in Ioo 0 π, Real.exp (r * Real.cos θ) * Real.sin θ * (π - -π)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hs := Real.sin_pos_of_mem_Ioo hθ
      rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ => ?_)
      have hs := Real.sin_pos_of_mem_Ioo hθ
      have := Real.pi_pos
      show (0 : ℝ) ≤ _
      have : 0 ≤ π - -π := by linarith
      positivity
  rw [h1, integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1
  unfold shc; ring

/-! ## Rotations -/

/-- Space as a Euclidean space. -/
def toE : (ℝ × ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem measurePreserving_toE : MeasurePreserving toE := by
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm))

theorem toE_zero (z : ℝ × ℝ × ℝ) : toE z 0 = z.1 := rfl
theorem toE_one (z : ℝ × ℝ × ℝ) : toE z 1 = z.2.1 := rfl
theorem toE_two (z : ℝ × ℝ × ℝ) : toE z 2 = z.2.2 := rfl

theorem inner_toE (a z : ℝ × ℝ × ℝ) : inner ℝ (toE a) (toE z) = dot a z := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, toE_zero, toE_one, toE_two, RCLike.inner_apply, conj_trivial, dot]
  ring

theorem norm_toE (z : ℝ × ℝ × ℝ) : ‖toE z‖ = nrm z := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, toE_zero, toE_one, toE_two, Real.norm_eq_abs, sq_abs, nrm]

/-- The integral over the unit ball of `e^{⟨a, z/|z|⟩}`, up to the factor 3, is the integral over the sphere. -/
theorem lintegral_ball_dot (a : ℝ × ℝ × ℝ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), (Metric.ball 0 1).indicator (fun x =>
      ENNReal.ofReal (Real.exp (inner ℝ (toE a) (‖x‖⁻¹ • x)))) x =
      (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ 2)) * dirInt fun e => ENNReal.ofReal (Real.exp (dot a e)) := by
  have hm : Measurable ((Metric.ball 0 1).indicator (fun x : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal (Real.exp (inner ℝ (toE a) (‖x‖⁻¹ • x))))) :=
    Measurable.indicator (by fun_prop) measurableSet_ball
  have hsph := lintegral_spherical (hm.comp toE.measurable)
  simp only [Function.comp_def] at hsph
  rw [← measurePreserving_toE.lintegral_comp hm, hsph,
    ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun y => ?_
  by_cases hy : 0 < y
  swap
  · rw [indicator_of_notMem (show y ∉ Ioi 0 from hy), indicator_of_notMem (show y ∉ Ioo 0 1 from fun h => hy h.1)]
  have hn : ∀ b : ℝ × ℝ, ‖toE (y • dir b)‖ = y := fun b => by
    rw [norm_toE, nrm]
    have : (y • dir b).1 ^ 2 + (y • dir b).2.1 ^ 2 + (y • dir b).2.2 ^ 2 = y ^ 2 := by
      simp only [dir, Prod.smul_mk, smul_eq_mul]
      have h1 := Real.sin_sq_add_cos_sq b.1
      have h2 := Real.sin_sq_add_cos_sq b.2
      linear_combination (y ^ 2 * Real.sin b.1 ^ 2) * h2 + y ^ 2 * h1
    rw [this, Real.sqrt_sq hy.le]
  have hsm : ∀ b : ℝ × ℝ, inner ℝ (toE a) (‖toE (y • dir b)‖⁻¹ • toE (y • dir b)) = dot a (dir b) := fun b => by
    rw [hn, inner_smul_right, inner_toE]
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  rw [indicator_of_mem (show y ∈ Ioi 0 from hy)]
  by_cases h1 : y < 1
  · rw [indicator_of_mem (show y ∈ Ioo 0 1 from ⟨hy, h1⟩)]
    congr 1
    unfold dirInt
    refine lintegral_congr fun b => ?_
    dsimp only
    rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact h1), hsm]
  · rw [indicator_of_notMem (show y ∉ Ioo 0 1 from fun h => h1 h.2)]
    have : dirInt (fun e => (Metric.ball 0 1).indicator (fun x : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal (Real.exp (inner ℝ (toE a) (‖x‖⁻¹ • x)))) (toE (y • e))) = 0 := by
      unfold dirInt
      rw [← lintegral_zero (μ := volume.restrict angles)]
      refine lintegral_congr fun b => ?_
      dsimp only
      rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact h1), mul_zero]
    rw [this, mul_zero]

/-- `∫ e^{⟨ω, a⟩} dω = 4π sinh|a|/|a|`. -/
theorem dirInt_dot (a : ℝ × ℝ × ℝ) :
    dirInt (fun e => ENNReal.ofReal (Real.exp (dot a e))) = ENNReal.ofReal (4 * π * shc (nrm a)) := by
  rw [← dirInt_axis]
  have hax : (fun e : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp (nrm a * e.1))) =
      fun e => ENNReal.ofReal (Real.exp (dot (nrm a, 0, 0) e)) := by
    funext e; simp [dot]
  rw [hax]
  have hnn : 0 ≤ nrm a := Real.sqrt_nonneg _
  have hN : ‖toE (nrm a, 0, 0)‖ = ‖toE a‖ := by
    rw [norm_toE, norm_toE]
    simp [nrm]
  set O := (Submodule.span ℝ {toE (nrm a, 0, 0) - toE a})ᗮ.reflection with hO
  have hOe : O (toE (nrm a, 0, 0)) = toE a := Submodule.reflection_sub hN
  have hc0 : (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ 2)) ≠ 0 := by
    refine ((setLIntegral_pos_iff (by fun_prop)).2 ?_).ne'
    have : Function.support (fun y : ℝ => ENNReal.ofReal (y ^ 2)) ∩ Ioo 0 1 = Ioo 0 1 := by
      refine inter_eq_right.2 fun y hy => ?_
      simpa using hy.1.ne'
    simp [this]
  have hct : (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ 2)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo (0 : ℝ) 1, 1) (by simp) ?_
    refine setLIntegral_mono measurable_const fun y hy => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hy.1, hy.2])
  rw [← ENNReal.mul_right_inj hc0 hct, ← lintegral_ball_dot, ← lintegral_ball_dot]
  rw [← (LinearIsometryEquiv.measurePreserving O).lintegral_comp
    (Measurable.indicator (by fun_prop) measurableSet_ball)]
  refine lintegral_congr fun x => ?_
  have hi : inner ℝ (toE a) (‖O x‖⁻¹ • O x) = inner ℝ (toE (nrm a, 0, 0)) (‖x‖⁻¹ • x) := by
    rw [← hOe, ← map_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]
  by_cases h : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  · rw [indicator_of_mem h, indicator_of_mem (by simpa using h), hi]
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]

end MoT.S04L1
