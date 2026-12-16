import IGBlueprint.Lib.ArcFlow

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib

/-! Step (3a) of `backwardArc_flow`: survival of the backward angle flow,
from the separation of the interior trajectories from the driver.

The angle flow is built for a clamped field (Picard–Lindelöf on the whole
window); a first-exit argument with the Grönwall tracking of `ArcFlow` shows
it never meets the clamp. -/

/-- The angle field `-cot ((w - θ)/2)` with its denominator clamped below by `k`. -/
def clampF (w : ℝ → ℝ) (k r θ : ℝ) : ℝ :=
  -Real.cos ((w r - θ) / 2) / max (Real.sin ((w r - θ) / 2)) k

theorem clampF_abs_le (w : ℝ → ℝ) {k : ℝ} (hk : 0 < k) (r θ : ℝ) :
    |clampF w k r θ| ≤ 1 / k := by
  unfold clampF
  have hq : k ≤ max (Real.sin ((w r - θ) / 2)) k := le_max_right _ _
  rw [abs_div, abs_neg, abs_of_pos (hk.trans_le hq)]
  exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) hk hq

theorem clampF_eq {w : ℝ → ℝ} {k r θ : ℝ} (h : k ≤ Real.sin ((w r - θ) / 2)) :
    clampF w k r θ = -Real.cot ((w r - θ) / 2) := by
  unfold clampF
  rw [max_eq_left h, Real.cot_eq_cos_div_sin, neg_div]

theorem quot_lip_aux {pa pb qa qb k d : ℝ} (hk : 0 < k) (hqa : k ≤ qa) (hqb : k ≤ qb)
    (hp : |pa - pb| ≤ d) (hq : |qa - qb| ≤ d) (hpb : |pb| ≤ 1) :
    |-pa / qa - -pb / qb| ≤ (1 / k + 1 / (k * k)) * d := by
  have hqa0 : 0 < qa := hk.trans_le hqa
  have hqb0 : 0 < qb := hk.trans_le hqb
  have hqa1 : qa ≠ 0 := hqa0.ne'
  have hqb1 : qb ≠ 0 := hqb0.ne'
  have e : -pa / qa - -pb / qb = (pb - pa) / qa + pb * (qa - qb) / (qa * qb) := by
    field_simp
    ring
  rw [e]
  calc |(pb - pa) / qa + pb * (qa - qb) / (qa * qb)|
      ≤ |(pb - pa) / qa| + |pb * (qa - qb) / (qa * qb)| := abs_add_le _ _
    _ = |pa - pb| / qa + |pb| * |qa - qb| / (qa * qb) := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hqa0, abs_of_pos (mul_pos hqa0 hqb0),
          abs_sub_comm pb pa]
    _ ≤ d / k + 1 * d / (k * k) :=
        add_le_add (div_le_div₀ ((abs_nonneg _).trans hp) hp hk hqa)
          (div_le_div₀ (by nlinarith [abs_nonneg (qa - qb)])
            (mul_le_mul hpb hq (abs_nonneg _) zero_le_one)
            (mul_pos hk hk) (mul_le_mul hqa hqb hk.le hqa0.le))
    _ = (1 / k + 1 / (k * k)) * d := by ring

theorem clampF_lipschitz (w : ℝ → ℝ) {k : ℝ} (hk : 0 < k) (r : ℝ) :
    LipschitzWith (Real.toNNReal (1 / k + 1 / (k * k))) (clampF w k r) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hK : (0 : ℝ) ≤ 1 / k + 1 / (k * k) := by positivity
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  unfold clampF
  have hqa : k ≤ max (Real.sin ((w r - a) / 2)) k := le_max_right _ _
  have hqb : k ≤ max (Real.sin ((w r - b) / 2)) k := le_max_right _ _
  have hqa0 : 0 < max (Real.sin ((w r - a) / 2)) k := hk.trans_le hqa
  have hqb0 : 0 < max (Real.sin ((w r - b) / 2)) k := hk.trans_le hqb
  have hd : |(w r - a) / 2 - (w r - b) / 2| ≤ |a - b| := by
    rw [show (w r - a) / 2 - (w r - b) / 2 = (b - a) / 2 by ring, abs_div, abs_two,
      abs_sub_comm]
    have := abs_nonneg (a - b)
    linarith
  have hp : |Real.cos ((w r - a) / 2) - Real.cos ((w r - b) / 2)| ≤ |a - b| :=
    (Real.abs_cos_sub_cos_le _ _).trans hd
  have hq : |max (Real.sin ((w r - a) / 2)) k - max (Real.sin ((w r - b) / 2)) k| ≤ |a - b| :=
    (abs_max_sub_max_le_abs _ _ _).trans ((Real.abs_sin_sub_sin_le _ _).trans hd)
  have hpb : |Real.cos ((w r - b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  exact quot_lip_aux hk hqa hqb hp hq hpb

theorem clampF_continuousOn {w : ℝ → ℝ} {S : Set ℝ} (hw : ContinuousOn w S) {k : ℝ}
    (hk : 0 < k) (θ : ℝ) : ContinuousOn (fun r => clampF w k r θ) S := by
  unfold clampF
  have h1 : ContinuousOn (fun r => (w r - θ) / 2) S := (hw.sub continuousOn_const).div_const 2
  have h2 : ContinuousOn (fun r => max (Real.sin ((w r - θ) / 2)) k) S :=
    continuous_max.comp_continuousOn
      ((Real.continuous_sin.comp_continuousOn h1).prodMk continuousOn_const)
  exact (Real.continuous_cos.comp_continuousOn h1).neg.div h2
    (fun r _ => (hk.trans_le (le_max_right _ _)).ne')

theorem clamp_exists {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hw : ContinuousOn w (Icc s t))
    {k : ℝ} (hk : 0 < k) (x : ℝ) :
    ∃ θ : ℝ → ℝ, θ t = x ∧ ∀ r ∈ Icc s t, HasDerivWithinAt θ (clampF w k r (θ r)) (Icc s t) r := by
  have hL : (0 : ℝ) ≤ 1 / k := by positivity
  have hPL : IsPicardLindelof (clampF w k) (tmin := s) (tmax := t) ⟨t, hst, le_rfl⟩ x
      ⟨1 / k * (t - s), mul_nonneg hL (by linarith)⟩ 0 ⟨1 / k, hL⟩
      (Real.toNNReal (1 / k + 1 / (k * k))) :=
    { lipschitzOnWith := fun r _ => (clampF_lipschitz w hk r).lipschitzOnWith
      continuousOn := fun θ _ => clampF_continuousOn hw hk θ
      norm_le := fun r _ θ _ => by
        rw [Real.norm_eq_abs]
        exact clampF_abs_le w hk r θ
      mul_max_le := by
        show 1 / k * max (t - t) (t - s) ≤ 1 / k * (t - s) - 0
        rw [sub_self, max_eq_right (by linarith : (0 : ℝ) ≤ t - s), sub_zero] }
  obtain ⟨α, hα0, -, hαder⟩ := pl_exists_mem hPL (mem_closedBall_self (NNReal.coe_nonneg _))
  exact ⟨α, hα0, hαder⟩

theorem norm_one_sub_cis (ψ : ℝ) : ‖1 - cis ψ‖ = 2 * |Real.sin (ψ / 2)| := by
  have hre : (cis ψ).re = Real.cos ψ := by
    unfold cis
    exact Complex.exp_ofReal_mul_I_re ψ
  have him : (cis ψ).im = Real.sin ψ := by
    unfold cis
    exact Complex.exp_ofReal_mul_I_im ψ
  have e : ψ = 2 * (ψ / 2) := by ring
  have hc2 : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
    conv_lhs => rw [e]
    exact Real.cos_two_mul _
  have hs2 : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
    conv_lhs => rw [e]
    exact Real.sin_two_mul _
  have hsc := Real.sin_sq_add_cos_sq (ψ / 2)
  have hsq : ‖1 - cis ψ‖ ^ 2 = (2 * |Real.sin (ψ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him]
    rw [mul_pow, sq_abs, hc2, hs2]
    linear_combination (4 * Real.cos (ψ / 2) ^ 2 - 4) * hsc
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem sep_of_sin {a b : ℝ} (h : 0 ≤ Real.sin ((b - a) / 2)) :
    ‖1 - cis a * cis (-b)‖ = 2 * Real.sin ((b - a) / 2) := by
  rw [cis_mul_cis, ← sub_eq_add_neg, norm_one_sub_cis,
    show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg, abs_neg, abs_of_nonneg h]

/-- Survival from separation: if interior trajectories ending near `cis x` stay
`κ` away from the driver, the backward angle flow from `x` stays in the band. -/
theorem arc_survives_of_sep (w : ℝ → ℝ) (s t : ℝ) (hst : s < t) (hw : ContinuousOn w (Icc s t))
    (x : ℝ) (hb : x ∈ Ioo (w t - 2 * π) (w t)) {κ : ℝ} (hκ : 0 < κ) {N : Set ℂ}
    (hN : N ∈ 𝓝 (cis x))
    (hsep : ∀ z ∈ N ∩ D, ∀ y : ℝ → ℂ,
      SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s).toNNReal y →
      y ((t - s).toNNReal : ℝ) = z → ∀ u ∈ Icc (0 : ℝ) (t - s).toNNReal,
        κ ≤ ‖1 - y u * cis (-w (s + u))‖) :
    ∃ θ : ℝ → ℝ, θ t = x ∧ (∀ r ∈ Icc s t, θ r ∈ Ioo (w r - 2 * π) (w r)) ∧
      ∀ r ∈ Icc s t, HasDerivWithinAt θ (-Real.cot ((w r - θ r) / 2)) (Icc s t) r := by
  obtain ⟨T, hTe⟩ : ∃ T : ℝ≥0, T = (t - s).toNNReal := ⟨_, rfl⟩
  have hTv : (T : ℝ) = t - s := by
    rw [hTe]
    exact Real.coe_toNNReal _ (by linarith)
  rw [← hTe] at hsep
  obtain ⟨W, hWe⟩ : ∃ W : Angle, W = fun u : ℝ≥0 => w (s + (u : ℝ)) := ⟨_, rfl⟩
  rw [← hWe] at hsep
  have hWu : ∀ u : ℝ, 0 ≤ u → W u.toNNReal = w (s + u) := fun u hu => by
    rw [hWe]
    show w (s + ((u.toNNReal : ℝ≥0) : ℝ)) = w (s + u)
    rw [Real.coe_toNNReal _ hu]
  have hmap : MapsTo (fun u : ℝ => s + u) (Icc 0 (T : ℝ)) (Icc s t) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) := by
    have : ContinuousOn (fun r : ℝ => w (s + r)) (Icc 0 (T : ℝ)) :=
      hw.comp (continuousOn_const.add continuousOn_id) hmap
    exact this.congr (fun u hu => hWu u hu.1)
  have hWq : ∀ q : ℝ, q ≤ T → W ((T : ℝ) - q).toNNReal = w (t - q) := fun q hq => by
    rw [hWu _ (by linarith), show s + ((T : ℝ) - q) = t - q by rw [hTv]; ring]
  have hcl : cis x ∈ closure D := by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (norm_cis x).le
  have hnear : ∀ ε > 0, ∃ z ∈ N ∩ D, ‖z - cis x‖ < ε := by
    intro ε hε
    obtain ⟨z, ⟨hzN, hzb⟩, hzD⟩ :=
      mem_closure_iff_nhds.1 hcl _ (inter_mem hN (ball_mem_nhds _ hε))
    exact ⟨z, ⟨hzN, hzD⟩, by rwa [mem_ball, dist_eq_norm] at hzb⟩
  have hk : 0 < κ / 4 := by linarith
  obtain ⟨θ, hθt, hθd⟩ := clamp_exists hst.le hw hk x
  have hθc : ContinuousOn θ (Icc s t) := fun r hr => (hθd r hr).continuousWithinAt
  obtain ⟨σ, hσe⟩ : ∃ σ : ℝ → ℝ, σ = fun r => Real.sin ((w r - θ r) / 2) := ⟨_, rfl⟩
  have hσ : ∀ r, σ r = Real.sin ((w r - θ r) / 2) := fun r => by rw [hσe]
  have hσc : ContinuousOn σ (Icc s t) := by
    rw [hσe]
    exact Real.continuous_sin.comp_continuousOn ((hw.sub hθc).div_const 2)
  -- the endpoint
  have hσt : κ / 2 ≤ σ t := by
    by_contra hc
    push Not at hc
    obtain ⟨z, ⟨hzN, hzD⟩, hz⟩ := hnear (κ - 2 * σ t) (by linarith)
    obtain ⟨y, hyT, hy⟩ := backward_exists hW hzD
    have h1 := hsep z ⟨hzN, hzD⟩ y hy hyT T ⟨T.coe_nonneg, le_rfl⟩
    rw [hyT, show s + (T : ℝ) = t by rw [hTv]; ring] at h1
    have hpos : 0 ≤ Real.sin ((w t - x) / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.2]) (by linarith [hb.1])).le
    have h3 := norm_sub_le (1 - cis x * cis (-w t)) ((z - cis x) * cis (-w t))
    rw [show 1 - cis x * cis (-w t) - (z - cis x) * cis (-w t) = 1 - z * cis (-w t) by ring,
      norm_mul, norm_cis, mul_one, sep_of_sin hpos] at h3
    have hσt' : σ t = Real.sin ((w t - x) / 2) := by rw [hσ, hθt]
    linarith
  -- one tracking step on a final window `[r₀, t]`
  have hkey : ∀ r₀ ∈ Icc s t, (∀ r ∈ Icc r₀ t, κ / 3 ≤ σ r) → κ / 2 ≤ σ r₀ := by
    intro r₀ hr₀ hge
    obtain ⟨T', hT'e⟩ : ∃ T' : ℝ, T' = t - r₀ := ⟨_, rfl⟩
    have hT'0 : 0 ≤ T' := by rw [hT'e]; linarith [hr₀.2]
    have hT'T : T' ≤ T := by rw [hT'e, hTv]; linarith [hr₀.1]
    have hmapq : MapsTo (fun q : ℝ => t - q) (Icc 0 T') (Icc r₀ t) :=
      fun q hq => ⟨by rw [hT'e] at hq; linarith [hq.2], by linarith [hq.1]⟩
    have hd : ∀ r ∈ Icc r₀ t,
        HasDerivWithinAt θ (-Real.cot ((w r - θ r) / 2)) (Icc r₀ t) r := by
      intro r hr
      have hrs : r ∈ Icc s t := ⟨hr₀.1.trans hr.1, hr.2⟩
      have hk' : κ / 4 ≤ Real.sin ((w r - θ r) / 2) := by
        rw [← hσ]
        linarith [hge r hr]
      exact ((hθd r hrs).congr_deriv (clampF_eq hk')).mono (Icc_subset_Icc hr₀.1 le_rfl)
    have hg : ∀ q ∈ Icc (0 : ℝ) T', HasDerivWithinAt (fun q => cis (θ (t - q)))
        (revField W T q (cis (θ (t - q)))) (Icc 0 T') q := by
      intro q hq
      have hh : HasDerivWithinAt (fun q : ℝ => t - q) (-1) (Icc 0 T') q :=
        ((hasDerivAt_id q).const_sub t).hasDerivWithinAt
      have h1 := (hd _ (hmapq hq)).scomp q hh hmapq
      have h2 := ((h1.ofReal_comp).mul_const Complex.I).cexp
      have hs : Real.sin ((θ (t - q) - w (t - q)) / 2) ≠ 0 := by
        rw [show (θ (t - q) - w (t - q)) / 2 = -((w (t - q) - θ (t - q)) / 2) by ring,
          Real.sin_neg, neg_ne_zero]
        have := hge _ (hmapq hq)
        rw [hσ] at this
        exact (by linarith : (0 : ℝ) < Real.sin ((w (t - q) - θ (t - q)) / 2)).ne'
      have e : revField W T q (cis (θ (t - q))) = Complex.exp (↑(θ (t - q)) * Complex.I) *
          (↑((-1 : ℝ) • -Real.cot ((w (t - q) - θ (t - q)) / 2)) * Complex.I) := by
        unfold revField radField
        rw [hWq q (hq.2.trans hT'T), radQ_flow hs]
        unfold cis
        simp only [smul_eq_mul]
        push_cast
        ring
      rw [e]
      exact h2
    have hcθ : ∀ q ∈ Icc (0 : ℝ) T',
        2 * (κ / 3) ≤ ‖1 - cis (θ (t - q)) * cis (-W ((T : ℝ) - q).toNNReal)‖ := by
      intro q hq
      have h := hge _ (hmapq hq)
      rw [hσ] at h
      rw [hWq q (hq.2.trans hT'T),
        sep_of_sin (by linarith : (0 : ℝ) ≤ Real.sin ((w (t - q) - θ (t - q)) / 2))]
      linarith
    by_contra hc
    push Not at hc
    obtain ⟨K, hKe⟩ : ∃ K : ℝ≥0, K = Real.toNNReal (1 + 2 / ((κ / 3) * (κ / 3))) := ⟨_, rfl⟩
    obtain ⟨z, ⟨hzN, hzD⟩, hz⟩ := hnear (min (κ / 3) (κ - 2 * σ r₀) / Real.exp (K * T'))
      (div_pos (lt_min (by linarith) (by linarith)) (Real.exp_pos _))
    have hz' : ‖z - cis x‖ * Real.exp (K * T') < min (κ / 3) (κ - 2 * σ r₀) :=
      (lt_div_iff₀ (Real.exp_pos _)).1 hz
    obtain ⟨y, hyT, hy⟩ := backward_exists hW hzD
    have gx := gronwall_exit (v := revField W T)
      (S := fun q => {ζ | κ / 3 ≤ ‖1 - ζ * cis (-W ((T : ℝ) - q).toNNReal)‖}) (K := K)
      (f := fun q => y ((T : ℝ) - q)) (g := fun q => cis (θ (t - q))) (T := T') (ε := κ / 3)
      (fun q _ => by rw [hKe]; exact revField_lipschitz_far W T q (by linarith))
      (fun q hq => (solOn_rev hy q ⟨hq.1, hq.2.trans hT'T⟩).mono (Icc_subset_Icc le_rfl hT'T))
      hg
      (fun q hq => by
        show κ / 3 ≤ _
        linarith [hcθ q hq])
      (fun q hq hdist => by
        show κ / 3 ≤ _
        have h1 := hcθ q hq
        have h2 := norm_sub_norm_le (1 - cis (θ (t - q)) * cis (-W ((T : ℝ) - q).toNNReal))
          ((y ((T : ℝ) - q) - cis (θ (t - q))) * cis (-W ((T : ℝ) - q).toNNReal))
        rw [show 1 - cis (θ (t - q)) * cis (-W ((T : ℝ) - q).toNNReal) -
            (y ((T : ℝ) - q) - cis (θ (t - q))) * cis (-W ((T : ℝ) - q).toNNReal) =
            1 - y ((T : ℝ) - q) * cis (-W ((T : ℝ) - q).toNNReal) by ring,
          norm_mul, norm_cis, mul_one] at h2
        have hdist' : ‖y ((T : ℝ) - q) - cis (θ (t - q))‖ < κ / 3 := by
          rw [← dist_eq_norm]
          exact hdist
        linarith)
      (by
        show dist (y ((T : ℝ) - 0)) (cis (θ (t - 0))) * Real.exp (K * T') < κ / 3
        rw [sub_zero, sub_zero, hyT, hθt, dist_eq_norm]
        exact lt_of_lt_of_le hz' (min_le_left _ _))
    have g1 : dist (y ((T : ℝ) - T')) (cis (θ (t - T'))) ≤
        dist (y ((T : ℝ) - 0)) (cis (θ (t - 0))) * Real.exp (K * T') :=
      gx T' ⟨hT'0, le_rfl⟩
    rw [sub_zero, sub_zero, hyT, hθt, show (T : ℝ) - T' = r₀ - s by rw [hT'e, hTv]; ring,
      show t - T' = r₀ by rw [hT'e]; ring, dist_eq_norm, dist_eq_norm] at g1
    have h1 := hsep z ⟨hzN, hzD⟩ y hy hyT (r₀ - s)
      ⟨by linarith [hr₀.1], by rw [hTv]; linarith [hr₀.2]⟩
    rw [show s + (r₀ - s) = r₀ by ring] at h1
    have h2 := norm_sub_le (1 - cis (θ r₀) * cis (-w r₀)) ((y (r₀ - s) - cis (θ r₀)) * cis (-w r₀))
    have hge0 := hge r₀ ⟨le_rfl, hr₀.2⟩
    rw [hσ] at hge0
    rw [show 1 - cis (θ r₀) * cis (-w r₀) - (y (r₀ - s) - cis (θ r₀)) * cis (-w r₀) =
        1 - y (r₀ - s) * cis (-w r₀) by ring,
      norm_mul, norm_cis, mul_one,
      sep_of_sin (by linarith : (0 : ℝ) ≤ Real.sin ((w r₀ - θ r₀) / 2))] at h2
    have hm := min_le_right (κ / 3) (κ - 2 * σ r₀)
    have hσr := hσ r₀
    linarith
  -- first exit
  have hall : ∀ r ∈ Icc s t, κ / 3 < σ r := by
    by_contra hne
    push Not at hne
    obtain ⟨r₁, hr₁, hr₁'⟩ := hne
    have hBc : IsClosed (Icc s t ∩ σ ⁻¹' Iic (κ / 3)) :=
      hσc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hBb : BddAbove (Icc s t ∩ σ ⁻¹' Iic (κ / 3)) := ⟨t, fun r hr => hr.1.2⟩
    have hmem := hBc.csSup_mem ⟨r₁, hr₁, hr₁'⟩ hBb
    obtain ⟨r₀, hr₀e⟩ : ∃ r₀, r₀ = sSup (Icc s t ∩ σ ⁻¹' Iic (κ / 3)) := ⟨_, rfl⟩
    rw [← hr₀e] at hmem
    have hr₀v : σ r₀ ≤ κ / 3 := hmem.2
    have hr₀t : r₀ < t := by
      rcases lt_or_eq_of_le hmem.1.2 with h | h
      · exact h
      · rw [h] at hr₀v
        linarith
    have habove : ∀ r ∈ Ioc r₀ t, κ / 3 < σ r := by
      intro r hr
      by_contra hc
      push Not at hc
      have := le_csSup hBb ⟨⟨by linarith [hmem.1.1, hr.1], hr.2⟩, hc⟩
      rw [← hr₀e] at this
      linarith [hr.1]
    have hge : ∀ r ∈ Icc r₀ t, κ / 3 ≤ σ r := by
      have hC : IsClosed (Icc s t ∩ σ ⁻¹' Ici (κ / 3)) :=
        hσc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hsub : Ioc r₀ t ⊆ Icc s t ∩ σ ⁻¹' Ici (κ / 3) :=
        fun r hr => ⟨⟨by linarith [hmem.1.1, hr.1], hr.2⟩, (habove r hr).le⟩
      have hcl2 := hC.closure_subset_iff.2 hsub
      rw [closure_Ioc hr₀t.ne] at hcl2
      intro r hr
      exact (hcl2 hr).2
    have := hkey r₀ hmem.1 hge
    linarith
  refine ⟨θ, hθt, fun r hr => ?_, fun r hr => ?_⟩
  · have hφc : ContinuousOn (fun r => (w r - θ r) / 2) (Icc s t) := (hw.sub hθc).div_const 2
    have ht0 : 0 < (w t - θ t) / 2 := by rw [hθt]; linarith [hb.2]
    have htπ : (w t - θ t) / 2 < π := by rw [hθt]; linarith [hb.1]
    have hsub : Icc r t ⊆ Icc s t := Icc_subset_Icc hr.1 le_rfl
    have h0 : 0 < (w r - θ r) / 2 := by
      by_contra hc
      push Not at hc
      obtain ⟨r', hr', he⟩ := intermediate_value_Icc hr.2 (hφc.mono hsub) ⟨hc, ht0.le⟩
      have he' : (w r' - θ r') / 2 = 0 := he
      have := hall r' (hsub hr')
      rw [hσ, he', Real.sin_zero] at this
      linarith
    have hπ : (w r - θ r) / 2 < π := by
      by_contra hc
      push Not at hc
      obtain ⟨r', hr', he⟩ := intermediate_value_Icc' hr.2 (hφc.mono hsub) ⟨htπ.le, hc⟩
      have he' : (w r' - θ r') / 2 = π := he
      have := hall r' (hsub hr')
      rw [hσ, he', Real.sin_pi] at this
      linarith
    exact ⟨by linarith, by linarith⟩
  · have h := hall r hr
    rw [hσ] at h
    exact (hθd r hr).congr_deriv (clampF_eq (by linarith))

/-- `backwardArc_flow` from the separation of interior trajectories. -/
theorem backwardArc_flow_of_separated (w v : ℝ → ℝ) (s t : ℝ) (hst : s < t)
    (hw : ContinuousOn w (Icc s t)) (e : Side) (h : backwardArc w v s t e)
    (hsep : ∀ δ > 0,
      ContinuousOn (radialInv (fun u => w (s+u)) (t-s).toNNReal)
        (D ∪ cis '' {x | e.sign*(x-v t) ∈ Ioo 0 δ}) →
      MapsTo (radialInv (fun u => w (s+u)) (t-s).toNNReal)
        (cis '' {x | e.sign*(x-v t) ∈ Ioo 0 δ}) circle →
      ∀ x, e.sign * (x - v t) ∈ Ioo 0 δ → x ∈ Ioo (w t - 2 * π) (w t) →
        ∃ κ > 0, ∃ N ∈ 𝓝 (cis x), ∀ z ∈ N ∩ D, ∀ y : ℝ → ℂ,
          SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s).toNNReal y →
          y ((t - s).toNNReal : ℝ) = z → ∀ u ∈ Icc (0 : ℝ) (t - s).toNNReal,
            κ ≤ ‖1 - y u * cis (-w (s + u))‖) :
    BackwardFlow w v s t e :=
  backwardArc_flow_of_survive w v s t hst hw e h (fun δ hδ hF hM x hx hb => by
    obtain ⟨κ, hκ, N, hN, hs⟩ := hsep δ hδ hF hM x hx hb
    exact arc_survives_of_sep w s t hst hw x hb hκ hN hs)

end IGBlueprint.Lib
