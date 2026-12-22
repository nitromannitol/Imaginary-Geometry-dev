import IGBlueprint.Lib.N21_3FinPathGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 21.3: the inverse half-gap is integrable in time

Itô's formula for `√(sin²(X/2) + ε)` has a generator bounded below by a positive multiple of
`1/√(sin²(X/2) + ε)` up to a constant, because the drift of `sin²(X/2)` at a collision exceeds
the critical value by `d/c > 0`. Letting `ε → 0`, the times of collision have measure zero and
`1/sin(X/2)` is integrable in time. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- A smooth function equal to `√(r + ε)` near `[0, 1]`. -/
theorem exists_rt {ε : ℝ} (hε : 0 < ε) : ∃ f : ℝ → ℝ, ContDiff ℝ 3 f ∧
    ∀ r ∈ Icc (0 : ℝ) 1, f r = Real.sqrt (r + ε) ∧ deriv f r = 1 / (2 * Real.sqrt (r + ε)) ∧
      deriv (deriv f) r = -1 / (4 * Real.sqrt (r + ε) ^ 3) := by
  have hc : ∀ r ∈ Ioo (-ε) 2, ContDiffAt ℝ 3 (fun r => Real.sqrt (r + ε)) r := fun r hr => by
    have h0 : r + ε ≠ 0 := by linarith [hr.1]
    exact (contDiffAt_id.add contDiffAt_const).sqrt h0
  obtain ⟨f, hf, hfe⟩ := smooth_ext (a := -ε) (a' := 0) (b' := 1) (b := 2) (by linarith)
    (by norm_num) hc
  refine ⟨f, hf, fun r hr => ?_⟩
  have hd : ∀ y, 0 < y + ε → HasDerivAt (fun r => Real.sqrt (r + ε))
      (1 / (2 * Real.sqrt (y + ε))) y := fun y hy => by
    have h := ((hasDerivAt_id y).add_const ε).sqrt hy.ne'
    simpa using h
  have hr0 : 0 < r + ε := by linarith [hr.1]
  have hs := Real.sqrt_pos.2 hr0
  have e1 : deriv f =ᶠ[𝓝 r] fun y => 1 / (2 * Real.sqrt (y + ε)) := by
    have hev : ∀ᶠ y in 𝓝 r, 0 < y + ε :=
      (isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hr0
    filter_upwards [(hfe r hr).eventuallyEq_nhds, hev] with y hy hy0
    rw [hy.deriv_eq, (hd y hy0).deriv]
  refine ⟨(hfe r hr).self_of_nhds, e1.self_of_nhds, ?_⟩
  rw [e1.deriv_eq]
  have h2 : HasDerivAt (fun y => 1 / (2 * Real.sqrt (y + ε)))
      (-1 / (4 * Real.sqrt (r + ε) ^ 3)) r := by
    have h := ((hd r hr0).const_mul 2).inv (by positivity)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · field_simp; norm_num
    · simp only [Pi.inv_apply, one_div]
  exact h2.deriv

/-- `√(sin²(X/2) + ε)`. -/
def se (ε : ℝ) (v : ℝ) (e : PlaneRay) : ℝ := Real.sqrt (hs v e ^ 2 + ε)

theorem continuous_se (ε : ℝ) (e : PlaneRay) : Continuous fun v => se ε v e :=
  ((continuous_hs e).pow 2 |>.add continuous_const).sqrt

theorem se_pos {ε : ℝ} (hε : 0 < ε) (v : ℝ) (e : PlaneRay) : 0 < se ε v e :=
  Real.sqrt_pos.2 (by positivity)

theorem hs_le_se {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) (e : PlaneRay) : hs v e ≤ se ε v e :=
  Real.le_sqrt_of_sq_le (by linarith)

theorem se_sq {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) (e : PlaneRay) : se ε v e ^ 2 = hs v e ^ 2 + ε :=
  Real.sq_sqrt (by positivity)

/-- The constant of the estimate. -/
def invC (p : Seed) : ℝ := 2 + |p.A| / cco p + |p.b| / cco p

/-- **The generator of `√(sin²(X/2) + ε)` from below.** -/
theorem gen_rt_ge {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f)
    (hfe : ∀ r ∈ Icc (0 : ℝ) 1, f r = Real.sqrt (r + ε) ∧ deriv f r = 1 / (2 * Real.sqrt (r + ε)) ∧
      deriv (deriv f) r = -1 / (4 * Real.sqrt (r + ε) ^ 3)) (v : ℝ) (e : PlaneRay) :
    dco p / cco p / (2 * se ε v e) - invC p / 2 ≤ gen p (blk p 1 0 f) v e := by
  have hc := cco_pos hp
  have h0 := hs_nonneg v e
  have h1 := hs_le_one v e
  have hs1 := se_pos hε v e
  have hs2 := hs_le_se hε.le v e
  have hs3 := se_sq hε.le v e
  have hR : Real.sin (rX v e / 2) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [hs_nonneg v e, hs_le_one v e, show hs v e = Real.sin (rX v e / 2)
      from rfl]⟩
  obtain ⟨-, e1, e2⟩ := hfe _ hR
  have hg : gen p (blk p 1 0 f) v e = _ := (blk_along v e hk 1 0 hf).2
  rw [hg, e1, e2]
  have e3 : Real.sqrt (Real.sin (rX v e / 2) ^ 2 + ε) = se ε v e := rfl
  rw [e3]
  have hsin := sin_eq v e
  have hsin2 : Real.sin (rX v e) ^ 2 ≤ 4 * hs v e ^ 2 := by
    rw [hsin]
    nlinarith [Real.sin_sq_add_cos_sq (rX v e / 2), sq_nonneg (Real.sin (rX v e / 2)),
      sq_nonneg (hs v e)]
  have hsin1 : |Real.sin (rX v e)| ≤ 2 * hs v e := by
    rw [hsin, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hb : dco p / cco p + 1 / (4 * cco p ^ 2) - invC p * hs v e ≤ bet p v e := by
    rw [bet_eq hp hk]
    have i1 : p.A / cco p * hs v e ^ 2 ≤ |p.A| / cco p * hs v e := by
      have : p.A / cco p ≤ |p.A| / cco p := div_le_div_of_nonneg_right (le_abs_self _) hc.le
      have h3 : hs v e ^ 2 ≤ hs v e := by nlinarith
      exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))
    have i2 : -(|p.b| / cco p * hs v e) ≤ p.b / (2 * cco p) * Real.sin (rX v e) := by
      have : |p.b / (2 * cco p) * Real.sin (rX v e)| ≤ |p.b| / cco p * hs v e := by
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * cco p)]
        calc |p.b| / (2 * cco p) * |Real.sin (rX v e)| ≤ |p.b| / (2 * cco p) * (2 * hs v e) :=
              mul_le_mul_of_nonneg_left hsin1 (by positivity)
          _ = _ := by field_simp
      exact (abs_le.1 this).1
    unfold invC
    nlinarith
  have hz : dt2 0 (dY p v e) = 0 ∧ dt2 0 (uY v e) = 0 := by simp [dt2]
  have ha : aff 1 0 (Yv p v e) = 1 := by simp [aff]
  unfold gb
  rw [hz.1, hz.2, ha]
  have k1 : 1 / (2 * se ε v e) * (dco p / cco p + 1 / (4 * cco p ^ 2) - invC p * hs v e) ≤
      1 / (2 * se ε v e) * bet p v e := mul_le_mul_of_nonneg_left hb (by positivity)
  have k2 : (Real.sin (rX v e) / (2 * cco p)) ^ 2 ≤ se ε v e ^ 2 / cco p ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.sin (rX v e) ^ 2 ≤ 4 * se ε v e ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hc]
  have k3 : -(1 / (8 * cco p ^ 2 * se ε v e)) ≤
      1 / 2 * (-1 / (4 * se ε v e ^ 3)) * (Real.sin (rX v e) / (2 * cco p)) ^ 2 := by
    have h5 : 1 / (8 * se ε v e ^ 3) * (Real.sin (rX v e) / (2 * cco p)) ^ 2 ≤
        1 / (8 * se ε v e ^ 3) * (se ε v e ^ 2 / cco p ^ 2) :=
      mul_le_mul_of_nonneg_left k2 (by positivity)
    have h6 : 1 / (8 * se ε v e ^ 3) * (se ε v e ^ 2 / cco p ^ 2) =
        1 / (8 * cco p ^ 2 * se ε v e) := by field_simp
    have h7 : 1 / 2 * (-1 / (4 * se ε v e ^ 3)) * (Real.sin (rX v e) / (2 * cco p)) ^ 2 =
        -(1 / (8 * se ε v e ^ 3) * (Real.sin (rX v e) / (2 * cco p)) ^ 2) := by
      field_simp; ring
    rw [h7]; linarith
  have k4 : 1 / (2 * se ε v e) * (dco p / cco p + 1 / (4 * cco p ^ 2) - invC p * hs v e) =
      dco p / cco p / (2 * se ε v e) + 1 / (8 * cco p ^ 2 * se ε v e) -
        invC p / 2 * (hs v e / se ε v e) := by
    field_simp; ring
  have k5 : invC p / 2 * (hs v e / se ε v e) ≤ invC p / 2 := by
    have : 0 ≤ invC p := by unfold invC; positivity
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hs1).2 hs2)
  rw [k4] at k1
  linarith

/-! ### Bounds and measurability of the generators -/

theorem measurable_Yv (p : Seed) (v : ℝ) : Measurable (Yv p v) := by
  have h : Measurable (sg p v) := by
    have h1 := continuous_cis.measurable.comp (measurable_rU v)
    have h2 := continuous_cis.measurable.comp ((measurable_rU v).add (measurable_rX v))
    exact (measurable_const.mul h1).add (measurable_const.mul h2)
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact Complex.measurable_re.comp h
  · exact Complex.measurable_im.comp h

theorem measurable_dY (p : Seed) (v : ℝ) : Measurable (dY p v) := by
  have h1 := continuous_cis.measurable.comp (measurable_rU v)
  have h2 := continuous_cis.measurable.comp ((measurable_rU v).add (measurable_rX v))
  have h : Measurable fun e => sg p v e + Kco p * cis (rU v e) :=
    ((measurable_const.mul h1).add (measurable_const.mul h2)).add (measurable_const.mul h1)
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact (Complex.measurable_re.comp h).neg
  · exact (Complex.measurable_im.comp h).neg

theorem measurable_uY (v : ℝ) : Measurable (uY v) := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact (Real.measurable_sin.comp (measurable_rU v)).neg
  · exact Real.measurable_cos.comp (measurable_rU v)

theorem measurable_gen (p : Seed) {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) :
    Measurable fun z : ℝ × PlaneRay => gen p F z.1 z.2 := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun v e => gen p F v e)
    (fun e => continuous_gen p hF e) fun v => ?_
  have h1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (show 2 + 1 ≤ (3 : WithTop ℕ∞) by norm_num)).continuous_fderiv (by norm_num)
  have hc : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      fderiv ℝ F z.1 z.2.1 + (1 / 2) * fderiv ℝ (fderiv ℝ F) z.1 z.2.2 z.2.2 := by fun_prop
  exact hc.measurable.comp ((measurable_Yv p v).prodMk ((measurable_dY p v).prodMk
    (measurable_uY v)))

theorem measurable_dir (p : Seed) {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) :
    Measurable fun z : ℝ × PlaneRay => dir p F z.1 z.2 := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun v e => dir p F v e)
    (fun e => continuous_dir p hF e) fun v => ?_
  have h1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hc : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => fderiv ℝ F z.1 z.2 := by fun_prop
  exact hc.measurable.comp ((measurable_Yv p v).prodMk (measurable_uY v))

/-- The path quantities of a smooth function are bounded. -/
theorem exists_gen_bound (p : Seed) {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) :
    ∃ B, 0 ≤ B ∧ ∀ v e, |F (Yv p v e)| ≤ B ∧ |gen p F v e| ≤ B ∧ |dir p F v e| ≤ B := by
  set L := |cco p| + |uco p| + ‖Kco p‖ + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  have hb : ∀ v e, Yv p v e ∈ Metric.closedBall (0 : Fin 2 → ℝ) L ∧
      dY p v e ∈ Metric.closedBall (0 : Fin 2 → ℝ) L ∧
      uY v e ∈ Metric.closedBall (0 : Fin 2 → ℝ) L := fun v e => by
    have h1 := norm_sg_le p v e
    have h2 : ‖sg p v e + Kco p * cis (rU v e)‖ ≤ |cco p| + |uco p| + ‖Kco p‖ := by
      refine (norm_add_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul, norm_cis, mul_one]
    have hK := norm_nonneg (Kco p)
    refine ⟨?_, ?_, ?_⟩ <;> rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hL0] <;>
      intro i <;> rw [Real.norm_eq_abs] <;> fin_cases i
    · exact (Complex.abs_re_le_norm _).trans (by linarith)
    · exact (Complex.abs_im_le_norm _).trans (by linarith)
    · show |-(sg p v e + Kco p * cis (rU v e)).re| ≤ _
      rw [abs_neg]; exact (Complex.abs_re_le_norm _).trans (by linarith)
    · show |-(sg p v e + Kco p * cis (rU v e)).im| ≤ _
      rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans (by linarith)
    · show |-Real.sin (rU v e)| ≤ _
      rw [abs_neg]
      have := Real.abs_sin_le_one (rU v e); have := abs_nonneg (cco p)
      have := abs_nonneg (uco p); linarith
    · show |Real.cos (rU v e)| ≤ _
      have := Real.abs_cos_le_one (rU v e); have := abs_nonneg (cco p)
      have := abs_nonneg (uco p); linarith
  have h1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (show 2 + 1 ≤ (3 : WithTop ℕ∞) by norm_num)).continuous_fderiv (by norm_num)
  have hK := isCompact_closedBall (0 : Fin 2 → ℝ) L
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hc : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      fderiv ℝ F z.1 z.2.1 + (1 / 2) * fderiv ℝ (fderiv ℝ F) z.1 z.2.2 z.2.2 := by fun_prop
  obtain ⟨B2, hB2⟩ := (hK.prod (hK.prod hK)).exists_bound_of_continuousOn hc.continuousOn
  have hc' : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => fderiv ℝ F z.1 z.2 := by fun_prop
  obtain ⟨B3, hB3⟩ := (hK.prod hK).exists_bound_of_continuousOn hc'.continuousOn
  refine ⟨max (max B1 B2) (max B3 0), le_max_of_le_right (le_max_right _ _), fun v e => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hb v e
  exact ⟨(hB1 _ b1).trans (le_max_of_le_left (le_max_left _ _)),
    (hB2 (Yv p v e, dY p v e, uY v e) ⟨b1, b2, b3⟩).trans (le_max_of_le_left (le_max_right _ _)),
    (hB3 (Yv p v e, uY v e) ⟨b1, b3⟩).trans (le_max_of_le_right (le_max_left _ _))⟩

end IGBlueprint.Lib.N21_3Fin
