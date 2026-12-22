import IGBlueprint.Lib.WeakReflect

/-!
# Node 10.4: the cutoff in the physical band

`exists_phys`: a smooth cutoff equal to `1` on the part of the band of width `b + 1` at distance at least
`d / 2` from a set `Y`, and to `0` near `Y`, with energy bounded in terms of `b` and `d` only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Convolution Classical

namespace IGBlueprint.Lib.N10_4Fin

open IGBlueprint

/-- The mollification of a bounded continuous Lipschitz function is Lipschitz. -/
theorem lip_conv {g : ℂ → ℝ} {L : ℝ} (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (hgc : Continuous g) (φ : ContDiffBump (0 : ℂ)) (x y : ℂ) :
    |(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y| ≤ L * ‖x - y‖ := by
  have hi : ∀ x, Integrable fun t => φ.normed volume t * g (x - t) := fun x =>
    (φ.continuous_normed.mul (hgc.comp (by fun_prop))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have e : ∀ x, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
      ∫ t, φ.normed volume t * g (x - t) := fun x => rfl
  rw [e, e, ← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  have hn : ∀ t, 0 ≤ φ.normed volume t := fun t => φ.nonneg_normed t
  calc _ ≤ ∫ t, φ.normed volume t * (L * ‖x - y‖) := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (.of_forall fun t => ?_)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hn t)]
        refine mul_le_mul_of_nonneg_left ?_ (hn t)
        have := hg (x - t) (y - t)
        rwa [sub_sub_sub_cancel_right] at this
    _ = L * ‖x - y‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- **The cutoff in the physical band.** -/
theorem exists_phys {b d : ℝ} (hb : 0 < b) (hd : 0 < d) : ∃ M : ℝ, 0 < M ∧ ∀ (Y : Set ℂ) (h : ℝ),
    ∃ u : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ HasCompactSupport u ∧
      (∀ y ∈ Y, ∀ᶠ z in 𝓝 y, u z = 0) ∧
      (∀ z ∈ Sclosed, |z.re - h| ≤ b + 1 → (∀ y ∈ Y, d / 2 ≤ ‖z - y‖) → u z = 1) ∧
      ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ M := by
  set ρ : ℝ := min (d / 2) 1 with hρd
  have hρ : 0 < ρ := by positivity
  set L : ℝ := 4 / ρ with hLd
  have hL : 0 < L := by positivity
  refine ⟨L ^ 2 * (2 * (b + 2) * 10), by positivity, fun Y h => ?_⟩
  set Z : Set ℂ := Y ∪ {z | b + 2 ≤ |z.re - h| ∨ 5 ≤ |z.im|} with hZ
  have hZn : Z.Nonempty := ⟨5 * Complex.I, Or.inr (Or.inr (by simp))⟩
  set D : ℂ → ℝ := fun z => infDist z Z with hD
  have hDl : ∀ x y, |D x - D y| ≤ ‖x - y‖ := fun x y => by
    have := (lipschitz_infDist_pt Z).dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at this
    simpa using this
  set g : ℂ → ℝ := fun z => max 0 (min 1 (L * D z - 1)) with hg
  have hgl : ∀ x y, |g x - g y| ≤ L * ‖x - y‖ := fun x y => by
    have h1 : |g x - g y| ≤ |min 1 (L * D x - 1) - min 1 (L * D y - 1)| := by
      simpa only [hg, max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (min 1 (L * D x - 1))
        (min 1 (L * D y - 1)) 0
    have h2 : |min 1 (L * D x - 1) - min 1 (L * D y - 1)| ≤ |(L * D x - 1) - (L * D y - 1)| := by
      simpa only [min_comm (1 : ℝ)] using abs_min_sub_min_le_max (L * D x - 1) 1 (L * D y - 1) 1 |>.trans
        (by simp)
    have h3 : (L * D x - 1) - (L * D y - 1) = L * (D x - D y) := by ring
    rw [h3, abs_mul, abs_of_pos hL] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hDl x y) hL.le))
  have hgc : Continuous g := by
    have : Continuous D := continuous_infDist_pt Z
    fun_prop
  have hLρ : L * ρ = 4 := by rw [hLd]; field_simp
  have g0 : ∀ z, D z ≤ ρ / 4 → g z = 0 := fun z hz => by
    have h1 : L * D z ≤ 1 := by nlinarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have g1 : ∀ z, ρ / 2 ≤ D z → g z = 1 := fun z hz => by
    have h1 : 2 ≤ L * D z := by nlinarith
    simp only [hg]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let φ : ContDiffBump (0 : ℂ) := ⟨ρ / 16, ρ / 8, by positivity, by linarith⟩
  set u : ℂ → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hu
  have hball : ∀ {x z : ℂ}, x ∈ ball z φ.rOut → |D x - D z| < ρ / 8 := fun {x z} hx => by
    have h1 : ‖x - z‖ < ρ / 8 := by rw [← dist_eq_norm]; exact hx
    exact (hDl x z).trans_lt h1
  have u0 : ∀ z, D z ≤ ρ / 8 → u z = 0 := fun z hz => by
    have h1 : g z = 0 := g0 z (by linarith)
    rw [hu, φ.normed_convolution_eq_right fun x hx => ?_, h1]
    have := abs_lt.1 (hball hx)
    rw [h1, g0 x (by linarith [this.2])]
  have u1 : ∀ z, ρ ≤ D z → u z = 1 := fun z hz => by
    have h1 : g z = 1 := g1 z (by linarith)
    rw [hu, φ.normed_convolution_eq_right fun x hx => ?_, h1]
    have := abs_lt.1 (hball hx)
    rw [h1, g1 x (by linarith [this.1])]
  have us : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hgc.locallyIntegrable
  set Q : Set ℂ := Complex.re ⁻¹' Icc (h - (b + 2)) (h + (b + 2)) ∩ Complex.im ⁻¹' Icc (-5) 5 with hQ
  have hQc : IsCompact Q := by
    have e : Q = Complex.equivRealProdCLM ⁻¹' (Icc (h - (b + 2)) (h + (b + 2)) ×ˢ Icc (-5) 5) := by
      ext z; simp [hQ]; tauto
    rw [e]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  have hoff : ∀ z ∉ Q, u z = 0 := fun z hz => u0 z (by
    have h1 : z ∈ Z := by
      by_contra hn
      have h2 : ¬ (b + 2 ≤ |z.re - h| ∨ 5 ≤ |z.im|) := fun h3 => hn (Or.inr h3)
      rw [not_or, not_le, not_le, abs_lt, abs_lt] at h2
      exact hz ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩, ⟨h2.2.1.le, h2.2.2.le⟩⟩
    show infDist z Z ≤ _
    rw [infDist_zero_of_mem h1]
    positivity)
  have uc : HasCompactSupport u := HasCompactSupport.intro hQc hoff
  refine ⟨u, us, uc, fun y hy => ?_, fun z hz hzh hzY => u1 z ?_, ?_⟩
  · filter_upwards [ball_mem_nhds y (show 0 < ρ / 8 by positivity)] with z hz
    refine u0 z ((infDist_le_dist_of_mem (show y ∈ Z from Or.inl hy)).trans ?_)
    exact (mem_ball.1 hz).le
  · refine (le_infDist hZn).2 fun {y} hy => ?_
    rw [dist_eq_norm]
    rcases hy with hy | hy | hy
    · exact (min_le_left _ _).trans (hzY y hy)
    · refine (min_le_right _ _).trans ?_
      have h1 := Complex.abs_re_le_norm (z - y)
      rw [Complex.sub_re] at h1
      have h2 : |y.re - h| ≤ |z.re - h| + |z.re - y.re| := by
        calc |y.re - h| = |(z.re - h) - (z.re - y.re)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      linarith
    · refine (min_le_right _ _).trans ?_
      have h1 := Complex.abs_im_le_norm (z - y)
      rw [Complex.sub_im] at h1
      have h2 : |y.im| ≤ |z.im| + |z.im - y.im| := by
        calc |y.im| = |z.im - (z.im - y.im)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have h3 : |z.im| ≤ 4 := by
        rw [abs_of_nonneg hz.1]; linarith [hz.2, Real.pi_le_four]
      linarith
  · have hlip : LipschitzWith L.toNNReal u := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL.le]
      exact lip_conv hgl hgc φ x y
    have hfd : ∀ z, ‖fderiv ℝ u z‖ ≤ L := fun z => by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hlip
      rwa [Real.coe_toNNReal _ hL.le] at this
    have hfo : ∀ z ∉ Q, fderiv ℝ u z = 0 := fun z hz => by
      have h1 : u =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hQc.isClosed.isOpen_compl.mem_nhds hz] with w hw using hoff w hw
      rw [h1.fderiv_eq]; simp
    have hQm : MeasurableSet Q := hQc.isClosed.measurableSet
    have hQv : volume.real Q = 2 * (b + 2) * 10 := by
      rw [measureReal_def, hQ, WeakReflect.vol_box, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
      ring
    calc ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ ∫ z, Q.indicator (fun _ => L ^ 2) z := by
          refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
            ((integrable_indicator_iff hQm).2 (integrableOn_const hQc.measure_lt_top.ne))
            (.of_forall fun z => ?_)
          by_cases hz : z ∈ Q
          · rw [indicator_of_mem hz]
            exact pow_le_pow_left₀ (norm_nonneg _) (hfd z) 2
          · rw [indicator_of_notMem hz]
            simp [hfo z hz]
      _ = _ := by rw [integral_indicator hQm, setIntegral_const, hQv, smul_eq_mul, mul_comm]

end IGBlueprint.Lib.N10_4Fin
