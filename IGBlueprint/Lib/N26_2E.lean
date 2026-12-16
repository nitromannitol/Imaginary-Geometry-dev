import IGBlueprint.Lib.N26_2R
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-!
# Node 26.2, the chart transfer (E3)

A logarithmic bound in the distance to the exceptional set transfers to a logarithmic bound in
`Im z` through any univalent chart of the half disk that avoids the exceptional set. Koebe's
covering estimate gives `dist(g z, K) ≥ c ρ |g'(z)|` on a disk of radius `ρ ≍ Im z`, and the
distortion theorem on disks tangent to the real axis gives `|g'(z)| ≥ m (Im z)^C₂`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeCovConst_mul_le_infDist
  koebeDistExp koebeDistExp_pos distortion_le_norm_deriv deriv_ne_zero_of_injOn)

/-- The bound of 26.2 in the distance to the exceptional set, restated with the body of
`IGBlueprint.logBound` (`S26Reflection.lean`, which this file must not import). -/
def logBound (f : ℂ → ℝ) (A K : Set ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ A \ K,
    |f z| ≤ C * (1 + max 0 (-Real.log (Metric.infDist z K)))

/-- Restated with the body of `IGBlueprint.chartBounds`. -/
def chartBounds (f : ℂ → ℝ) (A : Set ℂ) :=
  ∀ g r, bankChart A r g → chartBound (f ∘ g) r

theorem halfDisk_mono {u r : ℝ} (h : u ≤ r) : halfDisk u ⊆ halfDisk r :=
  fun _ hz => ⟨hz.1, Metric.ball_subset_ball h hz.2⟩

/-- **Derivative lower bound** for a univalent map of the half disk:
`|g'(z)| ≥ m (Im z)^C₂` on a smaller half disk. -/
theorem deriv_lower {g : ℂ → ℂ} {r u : ℝ} (hu : u ∈ Ioo 0 r)
    (hd : DifferentiableOn ℂ g (halfDisk r)) (hinj : InjOn g (halfDisk r)) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ halfDisk u, m * z.im ^ koebeDistExp ≤ ‖deriv g z‖ := by
  obtain ⟨hu0, hur⟩ := hu
  set s := (r - u) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hC₂ := koebeDistExp_pos
  set Q : Set ℂ := Metric.closedBall 0 (u + s) ∩ {w | s ≤ w.im} with hQdef
  have hQc : IsCompact Q :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hQsub : Q ⊆ halfDisk r := fun w hw =>
    ⟨show 0 < w.im from lt_of_lt_of_le hs0 hw.2,
      mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw.1) (by linarith))⟩
  have hQne : Q.Nonempty := by
    refine ⟨(s : ℂ) * Complex.I, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs0.le]
      linarith
    · show s ≤ ((s : ℂ) * Complex.I).im
      simp
  have hcont : ContinuousOn (fun w => ‖deriv g w‖) Q :=
    ((hd.analyticOnNhd (isOpen_halfDisk r)).deriv.continuousOn.mono hQsub).norm
  obtain ⟨w₀, hw₀Q, hmin⟩ := hQc.exists_isMinOn hQne hcont
  have hm₀ : 0 < ‖deriv g w₀‖ :=
    norm_pos_iff.2 (deriv_ne_zero_of_injOn (isOpen_halfDisk r) hd hinj (hQsub hw₀Q))
  have hQb : ∀ w ∈ Q, ‖deriv g w₀‖ ≤ ‖deriv g w‖ := fun w hw => hmin hw
  have hS : 0 < s ^ koebeDistExp := Real.rpow_pos_of_pos hs0 _
  have hU : 0 < u ^ koebeDistExp := Real.rpow_pos_of_pos hu0 _
  refine ⟨‖deriv g w₀‖ / (s ^ koebeDistExp + u ^ koebeDistExp), div_pos hm₀ (add_pos hS hU),
    fun z hz => ?_⟩
  have hy0 : 0 < z.im := hz.1
  have hzu : ‖z‖ < u := mem_ball_zero_iff.1 hz.2
  have hyu : z.im < u := lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_im_le_norm z)) hzu
  have hY0 : 0 ≤ z.im ^ koebeDistExp := Real.rpow_nonneg hy0.le _
  have hyC : z.im ^ koebeDistExp ≤ u ^ koebeDistExp := Real.rpow_le_rpow hy0.le hyu.le hC₂.le
  rcases le_or_gt s z.im with hys | hys
  · -- `z` is in the compact set
    have hzQ : z ∈ Q := ⟨mem_closedBall_zero_iff.2 (by linarith), hys⟩
    refine le_trans ?_ (hQb z hzQ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hS hU)]
    exact mul_le_mul_of_nonneg_left (by linarith) hm₀.le
  · -- distortion on the disk of radius `s` tangent to the real axis
    set c : ℂ := (z.re : ℂ) + (s : ℂ) * Complex.I with hc
    have hcn : ‖c‖ ≤ |z.re| + s := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hball : Metric.ball c s ⊆ halfDisk r := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have him := Complex.abs_im_le_norm (w - c)
      have e : (w - c).im = w.im - s := by simp [hc]
      rw [e] at him
      refine ⟨show 0 < w.im by linarith [neg_abs_le (w.im - s)], ?_⟩
      rw [mem_ball_zero_iff]
      have := norm_le_norm_sub_add w c
      linarith
    have e : z - c = ((z.im - s : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hc]
    have hdist : dist z c = s - z.im := by
      rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    have hzc : z ∈ Metric.ball c s := by
      rw [Metric.mem_ball, hdist]
      linarith
    have hfrac : 1 - (s - z.im) / s = z.im / s := by
      rw [sub_div, div_self hs0.ne']
      ring
    have hdis := distortion_le_norm_deriv (hd.mono hball) (hinj.mono hball) hzc
    rw [hdist, hfrac] at hdis
    have hcQ : c ∈ Q := ⟨mem_closedBall_zero_iff.2 (by linarith), by simp [hc]⟩
    calc ‖deriv g w₀‖ / (s ^ koebeDistExp + u ^ koebeDistExp) * z.im ^ koebeDistExp
        ≤ ‖deriv g w₀‖ * (z.im ^ koebeDistExp / s ^ koebeDistExp) := by
          rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (add_pos hS hU) hS]
          nlinarith [mul_nonneg hm₀.le hY0]
      _ = ‖deriv g w₀‖ * (z.im / s) ^ koebeDistExp := by
          rw [Real.div_rpow hy0.le hs0.le]
      _ ≤ ‖deriv g c‖ * (z.im / s) ^ koebeDistExp :=
          mul_le_mul_of_nonneg_right (hQb c hcQ) (Real.rpow_nonneg (by positivity) _)
      _ ≤ ‖deriv g z‖ := hdis

/-- **Distance lower bound**: a univalent chart avoiding a nonempty set `K` stays at distance
`≥ c₀ (Im z)^(1 + C₂)` from it on a smaller half disk. -/
theorem infDist_lower {g : ℂ → ℂ} {r u : ℝ} {K : Set ℂ} (hu : u ∈ Ioo 0 r)
    (hd : DifferentiableOn ℂ g (halfDisk r)) (hinj : InjOn g (halfDisk r))
    (hK : K.Nonempty) (hmaps : ∀ z ∈ halfDisk r, g z ∉ K) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ halfDisk u,
      c₀ * z.im ^ (1 + koebeDistExp) ≤ Metric.infDist (g z) K := by
  obtain ⟨m, hm, hder⟩ := deriv_lower hu hd hinj
  obtain ⟨hu0, hur⟩ := hu
  have hκ₁ : 0 < (r - u) / r := div_pos (by linarith) (by linarith)
  have hκ₁1 : (r - u) / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨koebeCovConst * ((r - u) / r) * m, mul_pos (mul_pos koebeCovConst_pos hκ₁) hm,
    fun z hz => ?_⟩
  have hy0 : 0 < z.im := hz.1
  have hzu : ‖z‖ < u := mem_ball_zero_iff.1 hz.2
  have hyu : z.im < u := lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_im_le_norm z)) hzu
  have hρ : 0 < (r - u) / r * z.im := mul_pos hκ₁ hy0
  have hρu : (r - u) / r * z.im ≤ r - u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hball : Metric.ball z ((r - u) / r * z.im) ⊆ halfDisk r := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have him := Complex.abs_im_le_norm (w - z)
    rw [Complex.sub_im] at him
    refine ⟨show 0 < w.im by nlinarith [neg_abs_le (w.im - z.im)], ?_⟩
    rw [mem_ball_zero_iff]
    have := norm_le_norm_sub_add w z
    linarith
  have hk := koebeCovConst_mul_le_infDist hρ (hd.mono hball) (hinj.mono hball)
  have hsubK : K ⊆ (g '' Metric.ball z ((r - u) / r * z.im))ᶜ := by
    rintro k hk' ⟨w, hw, hwk⟩
    exact hmaps w (hball hw) (hwk ▸ hk')
  have hle := Metric.infDist_le_infDist_of_subset (x := g z) hsubK hK
  have hpow : z.im ^ (1 + koebeDistExp) = z.im * z.im ^ koebeDistExp := by
    rw [Real.rpow_add hy0, Real.rpow_one]
  have hdz := hder z hz
  calc koebeCovConst * ((r - u) / r) * m * z.im ^ (1 + koebeDistExp)
      = koebeCovConst * ((r - u) / r * z.im) * (m * z.im ^ koebeDistExp) := by
        rw [hpow]; ring
    _ ≤ koebeCovConst * ((r - u) / r * z.im) * ‖deriv g z‖ :=
        mul_le_mul_of_nonneg_left hdz (mul_nonneg koebeCovConst_pos.le hρ.le)
    _ ≤ _ := hk.trans hle

/-- **E3, the chart transfer**: a log bound in the distance to `K` on `L` gives the chart bound
through any univalent chart mapping the half disk into `L \ K`. -/
theorem chartBound_of_logBound' {L K : Set ℂ} {f : ℂ → ℝ} {g : ℂ → ℂ} {r : ℝ}
    (hL : logBound f L K) (hd : DifferentiableOn ℂ g (halfDisk r))
    (hinj : InjOn g (halfDisk r)) (hmaps : MapsTo g (halfDisk r) (L \ K)) :
    chartBound (f ∘ g) r := by
  intro u hu
  obtain ⟨C, hC, hfb⟩ := hL
  have hX0 : ∀ z : ℂ, 0 ≤ max 0 (-Real.log z.im) := fun z => le_max_left _ _
  rcases K.eq_empty_or_nonempty with hK | hK
  · refine ⟨C, hC, fun z hz => ?_⟩
    have h1 := hfb (g z) (hmaps (halfDisk_mono hu.2.le hz))
    rw [hK, Metric.infDist_empty, Real.log_zero, neg_zero, max_self] at h1
    show |f (g z)| ≤ _
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    linarith [hX0 z]
  · obtain ⟨c₀, hc₀, hdist⟩ := infDist_lower hu hd hinj hK (fun z hz => (hmaps hz).2)
    have hB : 0 ≤ 1 + koebeDistExp := by linarith [koebeDistExp_pos]
    refine ⟨C * (1 + |Real.log c₀| + (1 + koebeDistExp)),
      mul_pos hC (by linarith [abs_nonneg (Real.log c₀)]), fun z hz => ?_⟩
    have hzr : z ∈ halfDisk r := halfDisk_mono hu.2.le hz
    have h1 := hfb (g z) (hmaps hzr)
    have hy : 0 < z.im := hz.1
    have hpos : 0 < c₀ * z.im ^ (1 + koebeDistExp) := mul_pos hc₀ (Real.rpow_pos_of_pos hy _)
    have hlog : -Real.log (Metric.infDist (g z) K) ≤
        |Real.log c₀| + (1 + koebeDistExp) * max 0 (-Real.log z.im) := by
      have h2 := Real.log_le_log hpos (hdist z hz)
      rw [Real.log_mul hc₀.ne' (Real.rpow_pos_of_pos hy _).ne', Real.log_rpow hy] at h2
      have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 (-Real.log z.im)) hB
      nlinarith [neg_abs_le (Real.log c₀)]
    have hmax : max 0 (-Real.log (Metric.infDist (g z) K)) ≤
        |Real.log c₀| + (1 + koebeDistExp) * max 0 (-Real.log z.im) :=
      max_le (add_nonneg (abs_nonneg _) (mul_nonneg hB (hX0 z))) hlog
    show |f (g z)| ≤ _
    calc |f (g z)| ≤ C * (1 + max 0 (-Real.log (Metric.infDist (g z) K))) := h1
      _ ≤ C * (1 + (|Real.log c₀| + (1 + koebeDistExp) * max 0 (-Real.log z.im))) := by
          gcongr
      _ ≤ C * (1 + |Real.log c₀| + (1 + koebeDistExp)) * (1 + max 0 (-Real.log z.im)) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          nlinarith [mul_nonneg (abs_nonneg (Real.log c₀)) (hX0 z), hX0 z]

/-- E3 in the form of report 04. -/
theorem chartBound_of_logBound {A K L : Set ℂ} {f : ℂ → ℝ} {g : ℂ → ℂ} {r : ℝ}
    (hL : logBound f L K) (hg : bankChart (A \ K) r g) (hmaps : MapsTo g (halfDisk r) L) :
    chartBound (f ∘ g) r :=
  chartBound_of_logBound' hL hg.2.1 hg.2.2.1 fun z hz => ⟨hmaps hz, (hg.2.2.2.1 hz).2⟩

/-- The local clause of 26.2 follows from the local log bounds. -/
theorem localClause {A K : Set ℂ} {f : ℂ → ℝ}
    (hlog : ∀ L ⊆ A, IsCompact L → logBound f L K) :
    ∀ L ⊆ A, IsCompact L → logBound f L K ∧
      ∀ g r, bankChart (A \ K) r g → MapsTo g (halfDisk r) L → chartBound (f ∘ g) r :=
  fun L hLA hL => ⟨hlog L hLA hL, fun _ _ hg hmaps => chartBound_of_logBound (hlog L hLA hL) hg hmaps⟩

/-- The whole-domain clauses of 26.2 follow from the whole-domain log bound. -/
theorem wholeClause {A K : Set ℂ} {f : ℂ → ℝ} (hA : IsOpen A)
    (hlog : logBound f A (K ∪ frontier A)) :
    logBound f A (K ∪ frontier A) ∧ chartBounds f (A \ K) := by
  refine ⟨hlog, fun g r hg => chartBound_of_logBound' hlog hg.2.1 hg.2.2.1 fun z hz => ?_⟩
  have h1 := hg.2.2.2.1 hz
  refine ⟨h1.1, fun h => ?_⟩
  rcases h with h | h
  · exact h1.2 h
  · rw [hA.frontier_eq] at h
    exact h.2 h1.1

theorem frontier_D : frontier D = circle :=
  frontier_ball (0 : ℂ) one_ne_zero

/-- The disk-coordinate clauses of 26.2 follow from the disk log bound. -/
theorem diskClause {K : Set ℂ} {f : ℂ → ℝ} (hlog : logBound f D (K ∪ circle)) :
    logBound f D (K ∪ circle) ∧ chartBounds f (D \ K) := by
  have h := wholeClause (A := D) (K := K) Metric.isOpen_ball (by rwa [frontier_D])
  rwa [frontier_D] at h

end IGBlueprint.Lib.N26_2
