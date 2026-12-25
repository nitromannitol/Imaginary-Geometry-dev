import IGBlueprint.Lib.PrintedP16CutoffNorm
import IGBlueprint.Lib.PrintedP16CutoffK4
import IGBlueprint.Lib.KoebeScaling

/-!
# Components cut off by the path: estimates for the normalized chart map

Used for `K5`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

theorem circleMap_eq_cis (r θ : ℝ) : circleMap 0 r θ = (r : ℂ) * cis θ := by
  simp [circleMap, cis]

/-! ### Two facts on analytic functions into the closed disk -/

/-- A function into the closed disk has a small derivative where its modulus is near `1`. -/
theorem norm_deriv_le_of_near {f : ℂ → ℂ} {x : ℂ} {s M : ℝ} (hs : 0 < s)
    (hd : DifferentiableOn ℂ f (ball x s)) (h1 : ∀ w ∈ ball x s, ‖f w‖ ≤ 1)
    (hM : 1 - ‖f x‖ < M) : ‖deriv f x‖ ≤ 4 * M / s := by
  have hM0 : 0 < M := lt_of_le_of_lt (sub_nonneg.2 (h1 x (mem_ball_self hs))) hM
  obtain ⟨c, hc, hcf⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * f x = (‖f x‖ : ℂ) := by
    rcases eq_or_ne (f x) 0 with h | h
    · exact ⟨1, norm_one, by simp [h]⟩
    · have hn : (‖f x‖ : ℂ) ≠ 0 := by simpa using h
      refine ⟨conj (f x) / (‖f x‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
        exact div_self (norm_ne_zero_iff.2 h)
      · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hn, mul_one]
  set G : ℂ → ℂ := fun w => c * f (x + w) - (‖f x‖ : ℂ) with hG
  have hmem : ∀ w ∈ ball (0 : ℂ) s, x + w ∈ ball x s := fun w hw => by
    simpa [mem_ball, dist_eq_norm] using hw
  have hGd : DifferentiableOn ℂ G (ball 0 s) :=
    ((hd.comp ((differentiable_const x).add differentiable_id).differentiableOn hmem).const_mul
      c).sub_const _
  have hGre : MapsTo G (ball 0 s) {z | z.re ≤ M} := by
    intro w hw
    have h2 : (c * f (x + w)).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hc, one_mul]
      exact h1 _ (hmem w hw)
    show (c * f (x + w) - (‖f x‖ : ℂ)).re ≤ M
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hG0 : G 0 = 0 := by simp [hG, hcf]
  have hsub : ball (0 : ℂ) (s / 2) ⊆ ball 0 s := ball_subset_ball (by linarith)
  have hmaps : MapsTo G (ball 0 (s / 2)) (closedBall (G 0) (2 * M)) := by
    intro w hw
    rw [hG0, mem_closedBall_zero_iff]
    refine (Complex.borelCaratheodory_zero hM0 hGd hGre hs (hsub hw) hG0).trans ?_
    have hw' : ‖w‖ < s / 2 := mem_ball_zero_iff.1 hw
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg w]
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hGd.mono hsub) hmaps (by linarith)
  have hderiv : deriv G 0 = c * deriv f x := by
    have hfx : HasDerivAt f (deriv f x) (x + 0) := by
      rw [add_zero]
      exact (hd.differentiableAt (ball_mem_nhds x hs)).hasDerivAt
    exact (((hfx.comp_const_add x 0).const_mul c).sub_const _).deriv
  rw [hderiv, norm_mul, hc, one_mul] at h
  refine h.trans_eq ?_
  field_simp
  ring

/-- A function into the closed disk whose value at `0` is near `1` is near `1` on compact sets. -/
theorem norm_sub_le_of_zero {f : ℂ → ℂ} {a ε : ℝ} {x : ℂ} (hd : DifferentiableOn ℂ f D)
    (h1 : ∀ w ∈ D, ‖f w‖ ≤ 1) (h0 : f 0 = a) (hε : 1 - a < ε) (hε0 : 0 < ε) (hx : x ∈ D) :
    ‖f x - a‖ ≤ 2 * ε * ‖x‖ / (1 - ‖x‖) := by
  refine Complex.borelCaratheodory_zero (f := fun w => f w - (a : ℂ)) hε0 (hd.sub_const _)
    (fun w hw => ?_) one_pos hx (sub_eq_zero.2 h0)
  show (f w - (a : ℂ)).re ≤ ε
  rw [Complex.sub_re, Complex.ofReal_re]
  have := (Complex.re_le_norm (f w)).trans (h1 w hw)
  linarith

/-! ### The Poisson bound -/

/-- A nonnegative harmonic function on the disk which is bounded near the circle and tends to `0`
radially off `B` is bounded by the Poisson integral of its bound over `B`. -/
theorem two_pi_mul_le {u : ℂ → ℝ} {C M : ℝ} {B : Set ℝ} {x : ℂ} (hu : ∀ z ∈ D, HarmonicAt u z)
    (h0 : ∀ z ∈ D, 0 ≤ u z) (hC : ∀ z ∈ D, 1 / 2 ≤ ‖z‖ → u z ≤ C) (hB : MeasurableSet B)
    (hBs : B ⊆ Ico 0 (2 * π))
    (hlim : ∀ θ ∈ Ico 0 (2 * π), θ ∉ B →
      Tendsto (fun r : ℝ => u ((r : ℂ) * cis θ)) (𝓝[<] 1) (𝓝 0))
    (hx : x ∈ D) (hM : 0 ≤ M)
    (hP : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ θ ∈ B, poissonKernel 0 x ((r : ℂ) * cis θ) ≤ M) :
    2 * π * u x ≤ M * C * volume.real B := by
  have hx1 : ‖x‖ < 1 := mem_D.1 hx
  set μ := volume.restrict (Ico (0 : ℝ) (2 * π)) with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
  set g : ℝ → ℝ → ℝ := fun r θ =>
    poissonKernel 0 x ((r : ℂ) * cis θ) * u ((r : ℂ) * cis θ) with hg
  set r₀ : ℝ := max ((1 + ‖x‖) / 2) (1 / 2) with hr₀
  have hr₀1 : r₀ < 1 := max_lt (by linarith) (by norm_num)
  have hnorm : ∀ r : ℝ, 0 ≤ r → ∀ θ, ‖(r : ℂ) * cis θ‖ = r := fun r hr θ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_cis_one, mul_one]
  have hrange : ∀ r ∈ Ioo r₀ 1, ‖x‖ < r ∧ 1 / 2 < r ∧ 0 ≤ r ∧ (1 + ‖x‖) / 2 < r := by
    intro r hr
    have h1 : (1 + ‖x‖) / 2 < r := (le_max_left _ _).trans_lt hr.1
    have h2 : 1 / 2 < r := (le_max_right _ _).trans_lt hr.1
    exact ⟨by linarith, h2, by linarith, h1⟩
  have hmemD : ∀ r ∈ Ioo r₀ 1, ∀ θ, (r : ℂ) * cis θ ∈ D := fun r hr θ =>
    mem_D.2 (by rw [hnorm r (hrange r hr).2.2.1]; exact hr.2)
  have hden : ∀ r ∈ Ioo r₀ 1, ∀ θ, 0 < ‖(r : ℂ) * cis θ - x‖ := by
    intro r hr θ
    have := norm_sub_norm_le ((r : ℂ) * cis θ) x
    rw [hnorm r (hrange r hr).2.2.1] at this
    linarith [(hrange r hr).1]
  have hPform : ∀ r ∈ Ioo r₀ 1, ∀ θ, poissonKernel 0 x ((r : ℂ) * cis θ)
      = (r ^ 2 - ‖x‖ ^ 2) / ‖(r : ℂ) * cis θ - x‖ ^ 2 := by
    intro r hr θ
    simp only [poissonKernel_def, sub_zero, hnorm r (hrange r hr).2.2.1]
  have hPnn : ∀ r ∈ Ioo r₀ 1, ∀ θ, 0 ≤ poissonKernel 0 x ((r : ℂ) * cis θ) := by
    intro r hr θ
    rw [hPform r hr]
    have := (hrange r hr).1
    exact div_nonneg (by nlinarith [norm_nonneg x]) (sq_nonneg _)
  have hPle : ∀ r ∈ Ioo r₀ 1, ∀ θ,
      poissonKernel 0 x ((r : ℂ) * cis θ) ≤ 4 / (1 - ‖x‖) := by
    intro r hr θ
    rw [hPform r hr]
    obtain ⟨h1, -, h3, h4⟩ := hrange r hr
    have hlow : r - ‖x‖ ≤ ‖(r : ℂ) * cis θ - x‖ := by
      have := norm_sub_norm_le ((r : ℂ) * cis θ) x
      rwa [hnorm r h3] at this
    have hpos : 0 < r - ‖x‖ := by linarith
    have h5 : (r - ‖x‖) ^ 2 ≤ ‖(r : ℂ) * cis θ - x‖ ^ 2 := pow_le_pow_left₀ hpos.le hlow 2
    rw [div_le_div_iff₀ (lt_of_lt_of_le (pow_pos hpos 2) h5) (by linarith)]
    have hn := norm_nonneg x
    have h6 : (r + ‖x‖) * (1 - ‖x‖) ≤ 4 * (r - ‖x‖) := by
      nlinarith [hr.2]
    nlinarith [mul_le_mul_of_nonneg_left h6 hpos.le]
  have hcont : ∀ r ∈ Ioo r₀ 1, Continuous (g r) := by
    intro r hr
    have hc : Continuous fun θ : ℝ => (r : ℂ) * cis θ := continuous_const.mul continuous_cis
    have h1 : Continuous fun θ : ℝ => u ((r : ℂ) * cis θ) :=
      continuous_iff_continuousAt.2 fun θ =>
        ContinuousAt.comp (g := u) (hu _ (hmemD r hr θ)).1.continuousAt hc.continuousAt
    have h2 : Continuous fun θ : ℝ => poissonKernel 0 x ((r : ℂ) * cis θ) := by
      have : (fun θ : ℝ => poissonKernel 0 x ((r : ℂ) * cis θ))
          = fun θ => (r ^ 2 - ‖x‖ ^ 2) / ‖(r : ℂ) * cis θ - x‖ ^ 2 := funext (hPform r hr)
      rw [this]
      exact continuous_const.div ((hc.sub continuous_const).norm.pow 2)
        fun θ => (pow_pos (hden r hr θ) 2).ne'
    exact h2.mul h1
  have hgnn : ∀ r ∈ Ioo r₀ 1, ∀ θ, 0 ≤ g r θ := fun r hr θ =>
    mul_nonneg (hPnn r hr θ) (h0 _ (hmemD r hr θ))
  have huC : ∀ r ∈ Ioo r₀ 1, ∀ θ, u ((r : ℂ) * cis θ) ≤ C := fun r hr θ =>
    hC _ (hmemD r hr θ) (by rw [hnorm r (hrange r hr).2.2.1]; exact (hrange r hr).2.1.le)
  have hgb : ∀ r ∈ Ioo r₀ 1, ∀ θ, g r θ ≤ 4 / (1 - ‖x‖) * C := fun r hr θ =>
    mul_le_mul (hPle r hr θ) (huC r hr θ) (h0 _ (hmemD r hr θ))
      (div_nonneg (by norm_num) (by linarith))
  set J : ℝ → ℝ := fun r => ∫ θ, Bᶜ.indicator (g r) θ ∂μ with hJ
  have hJ0 : Tendsto J (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto J (𝓝[<] 1) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ => 4 / (1 - ‖x‖) * C) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsLT hr₀1] with r hr
        exact ((hcont r hr).aestronglyMeasurable).indicator hB.compl
      · filter_upwards [Ioo_mem_nhdsLT hr₀1] with r hr
        refine ae_of_all _ fun θ => ?_
        refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [Real.norm_of_nonneg (hgnn r hr θ)]
        exact hgb r hr θ
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
        by_cases hθB : θ ∈ B
        · have : ∀ r, Bᶜ.indicator (g r) θ = 0 := fun r =>
            indicator_of_notMem (fun h : θ ∈ Bᶜ => h hθB) _
          simp only [this]
          exact tendsto_const_nhds
        · have : ∀ r, Bᶜ.indicator (g r) θ = g r θ := fun r => indicator_of_mem hθB _
          simp only [this]
          refine squeeze_zero' (g := fun r : ℝ => 4 / (1 - ‖x‖) * u ((r : ℂ) * cis θ)) ?_ ?_ ?_
          · filter_upwards [Ioo_mem_nhdsLT hr₀1] with r hr using hgnn r hr θ
          · filter_upwards [Ioo_mem_nhdsLT hr₀1] with r hr
            exact mul_le_mul_of_nonneg_right (hPle r hr θ) (h0 _ (hmemD r hr θ))
          · simpa using (hlim θ hθ hθB).const_mul (4 / (1 - ‖x‖))
    simpa using h
  have hmain : ∀ᶠ r in 𝓝[<] (1 : ℝ), 2 * π * u x ≤ M * C * volume.real B + J r := by
    filter_upwards [Ioo_mem_nhdsLT hr₀1, hP] with r hr hrP
    have hrx := (hrange r hr).1
    have hharm : HarmonicOnNhd u (closedBall (0 : ℂ) r) := fun z hz =>
      hu z (closedBall_subset_ball hr.2 hz)
    have havg := HarmonicOnNhd.circleAverage_poissonKernel_smul (c := 0) (R := r) (w := x) hharm
      (mem_ball_zero_iff.2 hrx)
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at havg
    have h1 : 2 * π * u x = ∫ θ, g r θ ∂μ := by
      rw [← havg, hμ, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_Ico_eq_integral_Ioc]
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      simp only [hg, Pi.smul_apply', smul_eq_mul, circleMap_eq_cis]
    have hgi : Integrable (g r) μ :=
      Integrable.of_bound (hcont r hr).aestronglyMeasurable (4 / (1 - ‖x‖) * C)
        (ae_of_all _ fun θ => by
          rw [Real.norm_of_nonneg (hgnn r hr θ)]
          exact hgb r hr θ)
    have hci : Integrable (B.indicator fun _ : ℝ => M * C) μ :=
      (integrable_const _).indicator hB
    have hji : Integrable (Bᶜ.indicator (g r)) μ := hgi.indicator hB.compl
    have h2 : ∫ θ, g r θ ∂μ
        ≤ ∫ θ, (B.indicator (fun _ => M * C) θ + Bᶜ.indicator (g r) θ) ∂μ := by
      refine integral_mono hgi (hci.add hji) fun θ => ?_
      by_cases hθ : θ ∈ B
      · rw [indicator_of_mem hθ, indicator_of_notMem (fun h : θ ∈ Bᶜ => h hθ), add_zero]
        exact mul_le_mul (hrP θ hθ) (huC r hr θ) (h0 _ (hmemD r hr θ)) hM
      · rw [indicator_of_notMem hθ, indicator_of_mem (show θ ∈ Bᶜ from hθ), zero_add]
    rw [integral_add hci hji, integral_indicator_const _ hB, smul_eq_mul] at h2
    have h3 : μ.real B = volume.real B := by
      rw [measureReal_def, measureReal_def, hμ, Measure.restrict_apply hB,
        inter_eq_left.2 hBs]
    rw [h3, mul_comm (volume.real B)] at h2
    rw [h1]
    exact h2
  have h := hJ0.const_add (M * C * volume.real B)
  rw [add_zero] at h
  exact ge_of_tendsto h hmain

/-! ### The chart maps at one time -/

end IGBlueprint.PrintedIV.Cutoff
