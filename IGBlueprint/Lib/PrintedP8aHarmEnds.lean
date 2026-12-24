import IGBlueprint.Lib.N26_2E
import IGBlueprint.Lib.KoebeScaling
import SupercriticalConformalCovariance.Frozen.IsConformalBijection

/-!
# A harmonic function of logarithmic growth with finitely many exceptional ends vanishes

`V` is a domain of the upper half plane which is a conformal image of the disc.  If `w` is harmonic on `V`, grows at
most logarithmically towards the boundary and infinity, and `w ∘ f` tends to zero at all but finitely many boundary
points of the disc, then `w` is zero.  Near an exceptional point the removability of an isolated boundary access
(`removable_access`) applies in a half disk chart, the growth bound being transported by the distortion theorem.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open InnerProductSpace (HarmonicAt HarmonicOnNhd)
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint IGBlueprint.Lib.N26_2

namespace IGBlueprint.PrintedIV

/-- Composition of a harmonic function with a holomorphic map. -/
theorem harmonicAt_comp_hol {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) : HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  obtain ⟨F, hFa, hFe⟩ := (hu.mono hsub).exists_analyticOnNhd_ball_re_eq
  have h1 : HarmonicAt (fun w => (F (g w)).re) z :=
    ((hFa (g z) (mem_ball_self ht)).comp hg).harmonicAt_re
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1
  have hb : ∀ᶠ w in 𝓝 z, g w ∈ ball (g z) t := hg.continuousAt.preimage_mem_nhds (ball_mem_nhds _ ht)
  filter_upwards [hb] with w hw
  exact hFe hw

/-- A harmonic function on the unit disc with boundary value zero at every point of the circle vanishes. -/
theorem eqOn_zero_of_boundary {u : ℂ → ℝ} (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hb : ∀ q ∈ sphere (0 : ℂ) 1, Tendsto u (𝓝[ball (0 : ℂ) 1] q) (𝓝 0)) : EqOn u 0 (ball 0 1) := by
  have key : ∀ v : ℂ → ℝ, HarmonicOnNhd v (ball (0 : ℂ) 1) →
      (∀ q ∈ sphere (0 : ℂ) 1, Tendsto v (𝓝[ball (0 : ℂ) 1] q) (𝓝 0)) → ∀ z ∈ ball (0 : ℂ) 1, v z ≤ 0 := by
    intro v hv hvb z hz
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hρ : ∃ ρ : ℝ, ‖z‖ < ρ ∧ ρ < 1 ∧ ∀ x : ℂ, ‖x‖ = ρ → v x ≤ ε := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      by_contra hc
      push Not at hc
      have hn : ∀ n : ℕ, ∃ x : ℂ, ‖x‖ = 1 - (1 - ‖z‖) / (n + 2) ∧ ε < v x := by
        intro n
        have h0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : (1 - ‖z‖) / ((n : ℝ) + 2) < 1 - ‖z‖ :=
          div_lt_self (by linarith) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
        have h2 : 0 < (1 - ‖z‖) / ((n : ℝ) + 2) := div_pos (by linarith) h0
        exact hc _ (by linarith) (by linarith)
      choose x hx hxv using hn
      have hlt : ∀ n, ‖x n‖ < 1 := fun n => by
        have : 0 < (1 - ‖z‖) / ((n : ℝ) + 2) :=
          div_pos (by linarith [mem_ball_zero_iff.1 hz]) (by positivity)
        rw [hx n]; linarith
      obtain ⟨q, _, φ, hφ, hq⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := x)
        (fun n => mem_closedBall_zero_iff.2 (hlt n).le)
      have hn1 : Tendsto (fun n => ‖x n‖) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (1 - ‖z‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        rw [sub_zero] at this
        exact this.congr fun n => (hx n).symm
      have hq1 : q ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact tendsto_nhds_unique hq.norm (hn1.comp hφ.tendsto_atTop)
      have hw : Tendsto (x ∘ φ) atTop (𝓝[ball (0 : ℂ) 1] q) :=
        tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall fun n => mem_ball_zero_iff.2 (hlt _)⟩
      have h3 := ((hvb q hq1).comp hw).eventually_lt_const hε
      obtain ⟨n, hn⟩ := h3.exists
      exact absurd hn (not_lt.2 (hxv (φ n)).le)
    obtain ⟨ρ, hzρ, hρ1, hρv⟩ := hρ
    have hρ0 : 0 < ρ := (norm_nonneg z).trans_lt hzρ
    obtain ⟨F, hFa, hFe⟩ := hv.exists_analyticOnNhd_ball_re_eq
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    have hd : DiffContOnCl ℂ (fun w => Complex.exp (F w)) (ball (0 : ℂ) ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hρ0.ne']
      exact fun w hw => ((hFa w (hsub hw)).differentiableAt.cexp).differentiableWithinAt
    have h4 : ‖Complex.exp (F z)‖ ≤ Real.exp ε := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw => ?_)
        (subset_closure (mem_ball_zero_iff.2 hzρ))
      rw [frontier_ball _ hρ0.ne'] at hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hw)
      have h5 : (F w).re = v w := hFe hw1
      rw [Complex.norm_exp, h5]
      exact Real.exp_le_exp.2 (hρv w (mem_sphere_zero_iff_norm.1 hw))
    have h6 : (F z).re = v z := hFe hz
    rw [Complex.norm_exp, h6] at h4
    exact Real.exp_le_exp.1 h4
  intro z hz
  have h1 := key u hu hb z hz
  have h2 := key (-u) hu.neg (fun q hq => by have := (hb q hq).neg; rwa [neg_zero] at this) z hz
  rw [Pi.neg_apply] at h2
  simp only [Pi.zero_apply]
  linarith

/-- A holomorphic map of the disc into the upper half plane grows at most like `(1 - |z|)⁻¹`. -/
theorem norm_le_of_mapsTo_half {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hH : ∀ z ∈ ball (0 : ℂ) 1, 0 < (f z).im) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 2 * ‖f 0‖ / (1 - ‖z‖) := by
  set a := f 0 with ha
  have haH : 0 < a.im := hH 0 (mem_ball_self one_pos)
  have hne : ∀ w ∈ ball (0 : ℂ) 1, f w - (starRingEnd ℂ) a ≠ 0 := by
    intro w hw h
    have h1 := congrArg Complex.im h
    rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h1
    have := hH w hw
    linarith
  set ψ : ℂ → ℂ := fun w => (f w - a) / (f w - (starRingEnd ℂ) a) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := (hf.sub_const _).div (hf.sub_const _) hne
  have hψ1 : ∀ w ∈ ball (0 : ℂ) 1, ‖ψ w‖ < 1 := by
    intro w hw
    have h1 : ‖f w - a‖ < ‖f w - (starRingEnd ℂ) a‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_pos haH (hH w hw)]
    rw [hψ]
    simp only [norm_div]
    exact (div_lt_one (norm_pos_iff.2 (hne w hw))).2 h1
  have hψ0 : ψ 0 = 0 := by simp [hψ, ← ha]
  have hs : ‖ψ z‖ ≤ ‖z‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hψd (fun w hw => mem_closedBall_zero_iff.2 (hψ1 w hw).le) hψ0
      (mem_ball_zero_iff.1 hz)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h2 : f z * (1 - ψ z) = a - (starRingEnd ℂ) a * ψ z := by
    have h3 : ψ z * (f z - (starRingEnd ℂ) a) = f z - a := div_mul_cancel₀ _ (hne z hz)
    linear_combination -h3
  have h4 : (1 - ‖z‖) ≤ ‖1 - ψ z‖ := by
    have h5 := norm_sub_norm_le (1 : ℂ) (ψ z)
    rw [norm_one] at h5
    linarith
  have h6 : ‖f z‖ * (1 - ‖z‖) ≤ 2 * ‖a‖ := by
    calc ‖f z‖ * (1 - ‖z‖) ≤ ‖f z‖ * ‖1 - ψ z‖ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = ‖a - (starRingEnd ℂ) a * ψ z‖ := by rw [← norm_mul, h2]
      _ ≤ ‖a‖ + ‖(starRingEnd ℂ) a * ψ z‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + ‖a‖ * 1 := by
          rw [norm_mul, Complex.norm_conj]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hψ1 z hz).le (norm_nonneg _))
      _ = 2 * ‖a‖ := by ring
  exact (le_div_iff₀ (by linarith)).2 h6

/-- **The uniqueness statement.** -/
theorem harmonic_zero_of_disc_limits (V : Set ℂ) (hVH : V ⊆ QuantumZipper.H)
    (f : ℂ → ℂ) (hf : IsConformalBijection f (ball 0 1) V) (E : Set ℂ) (hE : E.Finite)
    (w : ℂ → ℝ) (hw : HarmonicOnNhd w V) (hVo : IsOpen V) (K : ℝ)
    (hgrowth : ∀ z ∈ V, |w z| ≤ K * (1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z Vᶜ)⁻¹)))
    (hlim : ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E → Tendsto (fun z => w (f z)) (𝓝[ball (0 : ℂ) 1] q) (𝓝 0)) :
    EqOn w 0 V := by
  obtain ⟨hfd, hfb⟩ := hf
  set u : ℂ → ℝ := fun z => w (f z) with hu
  have huh : HarmonicOnNhd u (ball (0 : ℂ) 1) := fun z hz =>
    harmonicAt_comp_hol hVo hw (hfd.analyticAt (isOpen_ball.mem_nhds hz)) (hfb.mapsTo hz)
  have hbd : ∀ q ∈ sphere (0 : ℂ) 1, Tendsto u (𝓝[ball (0 : ℂ) 1] q) (𝓝 0) := by
    intro q hq
    by_cases hqE : q ∉ E
    · exact hlim q hq hqE
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero)
    -- the chart of the half plane which sends `0` to `q`
    set m : ℂ → ℂ := fun z => q * ((Complex.I - z) / (Complex.I + z)) with hm
    have hIz : ∀ z : ℂ, 0 ≤ z.im → Complex.I + z ≠ 0 := by
      intro z hz h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hmsq : ∀ z : ℂ, 0 ≤ z.im → 1 - ‖m z‖ ^ 2 = 4 * z.im / ‖Complex.I + z‖ ^ 2 := by
      intro z hz
      have h0 : Complex.normSq (Complex.I + z) ≠ 0 := (Complex.normSq_pos.2 (hIz z hz)).ne'
      rw [hm]
      simp only [norm_mul, hq1, one_mul, norm_div, div_pow, Complex.sq_norm]
      rw [eq_div_iff h0, sub_mul, one_mul, div_mul_cancel₀ _ h0, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
      ring
    have hmin : ∀ z : ℂ, 0 < z.im → m z ∈ ball (0 : ℂ) 1 := by
      intro z hz
      have h1 : 0 < 1 - ‖m z‖ ^ 2 := by
        rw [hmsq z hz.le]
        exact div_pos (by linarith) (pow_pos (norm_pos_iff.2 (hIz z hz.le)) 2)
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg (m z)]
    have hmreal : ∀ x : ℝ, m x ∈ sphere (0 : ℂ) 1 := by
      intro x
      have h1 : 1 - ‖m x‖ ^ 2 = 0 := by rw [hmsq x (by simp)]; simp
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (m x)]
    have hmc : ∀ z : ℂ, 0 ≤ z.im → ContinuousAt m z := fun z hz =>
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (hIz z hz))
    have hma : ∀ z : ℂ, 0 ≤ z.im → AnalyticAt ℂ m z := fun z hz =>
      analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
        (analyticAt_const.add analyticAt_id) (hIz z hz))
    have hm0 : m 0 = q := by simp [hm]
    have hmq : ∀ z : ℂ, 0 ≤ z.im → m z = q → z = 0 := by
      intro z hz h
      have h1 : (Complex.I - z) / (Complex.I + z) = 1 :=
        mul_left_cancel₀ hq0 (by rw [mul_one]; exact h)
      rw [div_eq_one_iff_eq (hIz z hz)] at h1
      linear_combination (-1 / 2 : ℂ) * h1
    have hminj : InjOn m {z : ℂ | 0 < z.im} := by
      intro a ha b hb h
      have h1 := mul_left_cancel₀ hq0 h
      rw [div_eq_div_iff (hIz a (le_of_lt ha)) (hIz b (le_of_lt hb))] at h1
      have h2 : 2 * Complex.I * (b - a) = 0 := by linear_combination h1
      have h3 : b - a = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        · exact h
      exact (sub_eq_zero.1 h3).symm
    obtain ⟨r, hr, hr2, hrE⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∀ x : ℝ, |x| < r → x ≠ 0 → m x ∉ E := by
      have h1 : (E \ {q})ᶜ ∈ 𝓝 (m 0) := by
        rw [hm0]
        exact (hE.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
      have h2 := (hmc 0 (by simp)).preimage_mem_nhds h1
      obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.1 h2
      refine ⟨min t (1 / 2), lt_min ht (by norm_num), min_le_right _ _, fun x hx hx0 hxE => ?_⟩
      have h3 : (x : ℂ) ∈ ball (0 : ℂ) t := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact hx.trans_le (min_le_left _ _)
      refine hsub h3 ⟨hxE, fun h => hx0 ?_⟩
      have := hmq x (by simp) h
      exact_mod_cast this
    set g : ℂ → ℝ := fun z => u (m z) with hg
    have hgh : Harmonic (halfDisk r) g := fun z hz =>
      harmonicAt_comp_hol isOpen_ball huh (hma z (le_of_lt hz.1)) (hmin z hz.1)
    have hgbd : ∀ x ∈ Ioo (-r) r, x ≠ 0 → Tendsto g (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
      intro x hx hx0
      have h1 : Tendsto m (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[ball (0 : ℂ) 1] (m x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hmc x (by simp)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact hmin z hz
      exact (hlim (m x) (hmreal x) (hrE x (abs_lt.2 ⟨hx.1, hx.2⟩) hx0)).comp h1
    have hcb : chartBound g r := by
      intro s hs
      set g₁ : ℂ → ℂ := fun z => f (m z) with hg₁
      have hg₁d : DifferentiableOn ℂ g₁ (halfDisk r) := fun z hz =>
        ((hfd.analyticAt (isOpen_ball.mem_nhds (hmin z hz.1))).differentiableAt.comp z
          (hma z (le_of_lt hz.1)).differentiableAt).differentiableWithinAt
      have hg₁i : InjOn g₁ (halfDisk r) := fun a ha b hb h =>
        hminj ha.1 hb.1 (hfb.injOn (hmin a ha.1) (hmin b hb.1) h)
      obtain ⟨μ, hμ, hder⟩ := deriv_lower hs hg₁d hg₁i
      set e := QuantumZipper.CA.Koebe.koebeDistExp with he
      have he0 : 0 < e := QuantumZipper.CA.Koebe.koebeDistExp_pos
      set t := min 1 ((r - s) / r) with ht
      have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith [hs.2]) hr)
      set c := t * μ / 4 with hc
      have hc0 : 0 < c := by positivity
      set A := 1 + Real.log (1 + 4 * ‖f 0‖) + Real.log (1 + c⁻¹) with hA
      have hA0 : 0 < A := by
        have h1 : 0 ≤ Real.log (1 + 4 * ‖f 0‖) := Real.log_nonneg (by linarith [norm_nonneg (f 0)])
        have h2 : 0 ≤ Real.log (1 + c⁻¹) := Real.log_nonneg (by linarith [inv_pos.2 hc0])
        linarith
      refine ⟨(|K| + 1) * (A + e + 2), mul_pos (by positivity) (by linarith), fun z hz => ?_⟩
      have hzim : 0 < z.im := hz.1
      have hzs : ‖z‖ < s := mem_ball_zero_iff.1 hz.2
      have hzr : ‖z‖ < r := hzs.trans hs.2
      have hyr : z.im ≤ r := (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hzr.le)
      have hy1 : z.im ≤ 1 := by linarith
      have hzU : z ∈ halfDisk r := ⟨hz.1, mem_ball_zero_iff.2 hzr⟩
      set L := -Real.log z.im with hL
      have hL0 : 0 ≤ L := by
        have := Real.log_nonpos hzim.le hy1
        rw [hL]; linarith
      have hmz := hmin z hzim
      have hV1 : g₁ z ∈ V := hfb.mapsTo hmz
      -- the upper bound of the image point
      have hsmall : z.im / 2 ≤ 1 - ‖m z‖ := by
        have h1 := hmsq z hzim.le
        have h2 : ‖Complex.I + z‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_I]; linarith
        have h3 : 0 < ‖Complex.I + z‖ := norm_pos_iff.2 (hIz z hzim.le)
        have h4 : z.im ≤ 1 - ‖m z‖ ^ 2 := by
          rw [h1, le_div_iff₀ (pow_pos h3 2)]
          have : ‖Complex.I + z‖ ^ 2 ≤ 4 := by nlinarith
          nlinarith
        have h5 : ‖m z‖ < 1 := mem_ball_zero_iff.1 hmz
        nlinarith [norm_nonneg (m z), sq_nonneg (1 - ‖m z‖)]
      have hup : Real.log (1 + ‖g₁ z‖) ≤ Real.log (1 + 4 * ‖f 0‖) + L := by
        have h1 : ‖g₁ z‖ ≤ 4 * ‖f 0‖ / z.im := by
          refine (norm_le_of_mapsTo_half hfd (fun x hx => hVH (hfb.mapsTo hx)) hmz).trans ?_
          have h2 : 2 * ‖f 0‖ / (1 - ‖m z‖) ≤ 2 * ‖f 0‖ / (z.im / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsmall
          refine h2.trans (le_of_eq ?_)
          field_simp
          ring
        have h3 : 1 + ‖g₁ z‖ ≤ (1 + 4 * ‖f 0‖) / z.im := by
          rw [le_div_iff₀ hzim]
          rw [le_div_iff₀ hzim] at h1
          nlinarith
        refine (Real.log_le_log (by positivity) h3).trans (le_of_eq ?_)
        rw [Real.log_div (by positivity) hzim.ne', hL]
        ring
      -- the lower bound of the distance to the boundary
      have hdist : c * z.im ^ (e + 1) ≤ infDist (g₁ z) Vᶜ := by
        set ρ := min z.im (r - s) with hρ
        have hρ0 : 0 < ρ := lt_min hzim (by linarith [hs.2])
        have hρt : t * z.im ≤ ρ := by
          refine le_min ?_ ?_
          · exact mul_le_of_le_one_left hzim.le (min_le_left _ _)
          · calc t * z.im ≤ (r - s) / r * r :=
                  mul_le_mul (min_le_right _ _) hyr hzim.le (div_nonneg (by linarith [hs.2]) hr.le)
              _ = r - s := div_mul_cancel₀ _ hr.ne'
        have hsub : ball z ρ ⊆ halfDisk r := by
          intro x hx
          rw [mem_ball, dist_eq_norm] at hx
          constructor
          · have h1 := (Complex.abs_im_le_norm (x - z)).trans_lt (hx.trans_le (min_le_left _ _))
            rw [Complex.sub_im, abs_lt] at h1
            show 0 < x.im
            linarith [h1.1]
          · rw [mem_ball_zero_iff]
            have h1 := norm_le_norm_add_norm_sub' x z
            have h2 := hx.trans_le (min_le_right z.im (r - s))
            linarith
        have hq4 := IGBlueprint.Lib.KoebeScaling.ball_subset_image_quarter_disk hρ0
          (hg₁d.mono hsub) (hg₁i.mono hsub)
        have h1 : ρ * ‖deriv g₁ z‖ / 4 ≤ infDist (g₁ z) Vᶜ := by
          have hne : (Vᶜ).Nonempty := ⟨0, fun h => lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from hVH h))⟩
          refine (le_infDist hne).2 fun y hy => ?_
          by_contra hlt
          have h2 : y ∈ ball (g₁ z) (ρ * ‖deriv g₁ z‖ / 4) := by
            rw [mem_ball, dist_comm]; exact not_le.1 hlt
          obtain ⟨x, hx, rfl⟩ := hq4 h2
          exact hy (hfb.mapsTo (hmin x (hsub hx).1))
        refine le_trans ?_ h1
        have h3 := hder z ⟨hz.1, hz.2⟩
        rw [Real.rpow_add hzim, Real.rpow_one, hc]
        have h4 := mul_le_mul hρt h3 (mul_nonneg hμ.le (Real.rpow_nonneg hzim.le _)) hρ0.le
        nlinarith [h4]
      have hlow : Real.log (1 + (infDist (g₁ z) Vᶜ)⁻¹) ≤ Real.log (1 + c⁻¹) + (e + 1) * L := by
        have hp : 0 < z.im ^ (e + 1) := Real.rpow_pos_of_pos hzim _
        have hp1 : z.im ^ (e + 1) ≤ 1 := Real.rpow_le_one hzim.le hy1 (by linarith)
        have h1 : (infDist (g₁ z) Vᶜ)⁻¹ ≤ c⁻¹ / z.im ^ (e + 1) := by
          rw [div_eq_mul_inv, ← mul_inv]
          exact inv_anti₀ (mul_pos hc0 hp) hdist
        have h2 : 1 + (infDist (g₁ z) Vᶜ)⁻¹ ≤ (1 + c⁻¹) / z.im ^ (e + 1) := by
          have h3 : 1 ≤ 1 / z.im ^ (e + 1) := (one_le_div hp).2 hp1
          rw [add_div]
          exact add_le_add h3 h1
        have h4 : 0 < 1 + (infDist (g₁ z) Vᶜ)⁻¹ :=
          add_pos_of_pos_of_nonneg one_pos (inv_nonneg.2 infDist_nonneg)
        refine (Real.log_le_log h4 h2).trans (le_of_eq ?_)
        rw [Real.log_div (by positivity) hp.ne', Real.log_rpow hzim, hL]
        ring
      have h1 := hgrowth (g₁ z) hV1
      have hX : 0 ≤ 1 + Real.log (1 + ‖g₁ z‖) + Real.log (1 + (infDist (g₁ z) Vᶜ)⁻¹) := by
        have h2 : 0 ≤ Real.log (1 + ‖g₁ z‖) := Real.log_nonneg (by linarith [norm_nonneg (g₁ z)])
        have h3 : 0 ≤ Real.log (1 + (infDist (g₁ z) Vᶜ)⁻¹) :=
          Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.2 infDist_nonneg))
        linarith
      have hmax : max 0 L = L := max_eq_right hL0
      show |g z| ≤ (|K| + 1) * (A + e + 2) * (1 + max 0 L)
      rw [hmax]
      calc |g z| = |w (g₁ z)| := rfl
        _ ≤ (|K| + 1) * (1 + Real.log (1 + ‖g₁ z‖) + Real.log (1 + (infDist (g₁ z) Vᶜ)⁻¹)) :=
            h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) hX)
        _ ≤ (|K| + 1) * ((A + e + 2) * (1 + L)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h5 : 0 ≤ (A + e + 2) * L - (e + 2) * L := by nlinarith [mul_nonneg hA0.le hL0]
            nlinarith [hup, hlow]
        _ = (|K| + 1) * (A + e + 2) * (1 + L) := by ring
    have h0 := (removable_access r hr g hgh hcb 0 ⟨neg_lt_zero.2 hr, hr⟩ hgbd).1
    rw [Complex.ofReal_zero] at h0
    -- back to the disc
    set n : ℂ → ℂ := fun x => Complex.I * ((q - x) / (q + x)) with hn
    have hqx : ∀ᶠ x in 𝓝 q, q + x ≠ 0 := by
      have h1 : q + q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hq0
      exact (continuousAt_const.add continuousAt_id).eventually_ne h1
    have hmn : ∀ x : ℂ, q + x ≠ 0 → m (n x) = x := by
      intro x hx
      have h1 : Complex.I + n x = Complex.I * (2 * q / (q + x)) := by
        rw [hn]; field_simp; ring
      have h2 : Complex.I - n x = Complex.I * (2 * x / (q + x)) := by
        rw [hn]; field_simp; ring
      rw [hm]
      simp only
      rw [h1, h2, mul_div_mul_left _ _ Complex.I_ne_zero, div_div_div_cancel_right₀ hx,
        mul_div_mul_left _ _ (two_ne_zero)]
      exact mul_div_cancel₀ _ hq0
    have hnim : ∀ x ∈ ball (0 : ℂ) 1, q + x ≠ 0 → 0 < (n x).im := by
      intro x hx hqx
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      have h1 : (n x).im = (1 - ‖x‖ ^ 2) / Complex.normSq (q + x) := by
        have h2 : (n x).im = ((q - x) / (q + x)).re := by simp [hn, Complex.mul_im]
        have h3 : ‖q‖ ^ 2 = q.re * q.re + q.im * q.im := by rw [Complex.sq_norm, Complex.normSq_apply]
        rw [hq1, one_pow] at h3
        rw [h2, Complex.div_re, ← add_div, Complex.sq_norm, Complex.normSq_apply x]
        congr 1
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        linear_combination -h3
      rw [h1]
      exact div_pos (by nlinarith [norm_nonneg x]) (Complex.normSq_pos.2 hqx)
    have hn0 : n q = 0 := by simp [hn]
    have hnc : ContinuousAt n q := by
      have h1 : q + q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hq0
      exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) h1)
    have h2 : Tendsto n (𝓝[ball (0 : ℂ) 1] q) (𝓝[QuantumZipper.H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hn0]; exact hnc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, hqx.filter_mono nhdsWithin_le_nhds] with x hx hx'
        exact hnim x hx hx'
    refine (h0.comp h2).congr' ?_
    filter_upwards [hqx.filter_mono nhdsWithin_le_nhds] with x hx
    show u (m (n x)) = u x
    rw [hmn x hx]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hfb.surjOn hz
  exact eqOn_zero_of_boundary huh hbd hx

end IGBlueprint.PrintedIV
