import IGBlueprint.Lib.PrintedP5PlaneGreen
import IGBlueprint.Lib.N26_1FinIndex
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# A mean with a value at infinity

A function harmonic off a compact set with a limit at infinity has a gradient of order the
inverse square of the distance, hence finite energy there; so its pairing with a test function
off the set is its grounded form.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Real
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N26_1Fin

theorem grad_decay {μ : ℂ → ℝ} {R0 : ℝ}
    (hμ : ∀ z : ℂ, R0 < ‖z‖ → InnerProductSpace.HarmonicAt μ z) {L : ℝ}
    (hL : Tendsto μ (cocompact ℂ) (𝓝 L)) :
    ∃ C R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖fderiv ℝ μ z‖ ≤ C / ‖z‖ ^ 2 := by
  set G : ℂ → ℂ := fun z => fderiv ℝ μ z 1 - Complex.I * fderiv ℝ μ z Complex.I with hG
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖G z‖ ≤ ε / ‖z‖ := by
    intro ε hε
    obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ, ∀ z : ℂ, R1 ≤ ‖z‖ → |μ z - L| < ε / 32 := by
      have h := (Metric.tendsto_nhds.1 hL) (ε / 32) (by positivity)
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h
      obtain ⟨a, ha⟩ := eventually_atTop.1 h
      exact ⟨a, fun z hz => ha ‖z‖ hz z rfl⟩
    refine ⟨max (2 * max R1 (R0 + 1)) 1, fun z hz => ?_⟩
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    have hzR : 2 * max R1 (R0 + 1) ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le one_pos hz1
    set r : ℝ := ‖z‖ / 2 with hr
    have hr0 : 0 < r := by positivity
    have hnear : ∀ y ∈ ball z r, max R1 (R0 + 1) ≤ ‖y‖ := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h1 := norm_sub_norm_le z y
      rw [norm_sub_rev] at h1
      linarith
    have hh : InnerProductSpace.HarmonicOnNhd μ (ball z r) := fun y hy =>
      hμ y (by
        have := le_trans (le_max_right _ _) (hnear y hy)
        linarith)
    obtain ⟨F, hF, hFre⟩ := hh.exists_analyticOnNhd_ball_re_eq
    have hzb : z ∈ ball z r := mem_ball_self hr0
    have hderiv : G z = deriv F z := by
      have h1 : HasDerivAt F (deriv F z) z := (hF z hzb).differentiableAt.hasDerivAt
      have h2 : HasFDerivAt (fun y => (F y).re) (Complex.reCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F z)).restrictScalars ℝ)) z :=
        Complex.reCLM.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)
      have h3 : μ =ᶠ[𝓝 z] fun y => (F y).re :=
        eventually_of_mem (isOpen_ball.mem_nhds hzb) fun y hy => (hFre hy).symm
      have h4 : ∀ v : ℂ, fderiv ℝ μ z v = (v * deriv F z).re := by
        intro v
        rw [h3.fderiv_eq, h2.fderiv]
        simp
      simp only [hG, h4]
      apply Complex.ext <;> simp
    set f : ℂ → ℂ := fun w => F (z + w) - F z with hf
    have hfd : DifferentiableOn ℂ f (ball 0 r) := by
      intro w hw
      have h1 : z + w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact mem_ball_zero_iff.1 hw
      exact (((hF _ h1).differentiableAt.comp w
        ((differentiableAt_const z).add differentiableAt_id)).sub_const _).differentiableWithinAt
    have hfm : MapsTo f (ball 0 r) {w | w.re ≤ ε / 16} := by
      intro w hw
      have h1 : z + w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact mem_ball_zero_iff.1 hw
      have e1 : (F (z + w)).re = μ (z + w) := hFre h1
      have e2 : (F z).re = μ z := hFre hzb
      have a := hR1 (z + w) (le_trans (le_max_left _ _) (hnear _ h1))
      have b := hR1 z (le_trans (le_max_left _ _) (hnear z hzb))
      rw [abs_lt] at a b
      show (f w).re ≤ ε / 16
      simp only [hf, Complex.sub_re, e1, e2]
      linarith [a.1, a.2, b.1, b.2]
    have hsphere : ∀ w ∈ sphere (0 : ℂ) (r / 2), ‖f w‖ ≤ ε / 8 := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      have hwb : w ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hw]
        linarith
      have h := Complex.borelCaratheodory_zero (M := ε / 16) (by positivity) hfd hfm hr0 hwb
        (by simp [hf])
      rw [hw] at h
      have h1 : 2 * (ε / 16) * (r / 2) / (r - r / 2) = ε / 8 := by
        field_simp
        ring
      linarith
    have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r :=
      closedBall_subset_ball (by linarith)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < r / 2)
      (hfd.diffContOnCl_ball hsub) hsphere
    have h5 : deriv f 0 = deriv F z := by
      rw [hf, deriv_sub_const, deriv_comp_const_add, add_zero]
    rw [h5] at hcauchy
    rw [hderiv]
    refine hcauchy.trans ?_
    have h6 : ε / 8 / (r / 2) = ε / 2 / ‖z‖ := by
      rw [hr]
      field_simp
      ring
    rw [h6]
    gcongr
    linarith
  set g : ℂ → ℂ := fun ζ => G ζ⁻¹ / ζ ^ 2 with hg
  set ρ : ℝ := (max R0 1)⁻¹ with hρ
  have hM : 0 < max R0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hρ0 : 0 < ρ := inv_pos.2 hM
  have hd : DifferentiableOn ℂ g (ball 0 ρ \ {0}) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by simpa using hζ.2
    have hn : R0 < ‖ζ⁻¹‖ := by
      rw [norm_inv]
      have h1 : ‖ζ‖ < (max R0 1)⁻¹ := mem_ball_zero_iff.1 hζ.1
      exact (le_max_left _ _).trans_lt ((lt_inv_comm₀ (norm_pos_iff.2 hζ0) hM).1 h1)
    have h2 : DifferentiableAt ℂ G ζ⁻¹ := _root_.HarmonicAt.differentiableAt_complex_partial (hμ _ hn)
    exact ((h2.comp ζ (differentiableAt_inv hζ0)).div (differentiableAt_pow 2)
      (pow_ne_zero _ hζ0)).differentiableWithinAt
  have ho : (fun ζ => g ζ - g 0) =o[𝓝[≠] 0] fun ζ => (ζ - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨R, hR⟩ := hsmall c hc
    have hR1 : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h1 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖ζ‖ < (max R 1)⁻¹ := by
      refine nhdsWithin_le_nhds (eventually_of_mem (ball_mem_nhds 0 (inv_pos.2 hR1)) ?_)
      intro y hy
      exact mem_ball_zero_iff.1 hy
    filter_upwards [h1, self_mem_nhdsWithin] with ζ hζ hζ0
    have hζ0' : ζ ≠ 0 := hζ0
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0'
    have h2 : R ≤ ‖ζ⁻¹‖ := by
      rw [norm_inv]
      exact (le_max_left _ _).trans ((lt_inv_comm₀ hn hR1).1 hζ).le
    have h3 := hR _ h2
    have h0 : g 0 = 0 := by simp [hg]
    rw [h0, sub_zero, sub_zero]
    simp only [hg, norm_div, norm_pow, norm_inv]
    rw [norm_inv] at h3
    rw [div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    field_simp
  have hu := Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds 0 hρ0) hd ho
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (ρ / 2)).exists_bound_of_continuousOn
    (hu.continuousOn.mono (closedBall_subset_ball (by linarith)))
  refine ⟨C, 2 * max R0 1, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hmem : z⁻¹ ∈ closedBall (0 : ℂ) (ρ / 2) := by
    rw [mem_closedBall_zero_iff, norm_inv, hρ]
    have h1 : (max R0 1)⁻¹ / 2 = (2 * max R0 1)⁻¹ := by
      rw [mul_inv]
      ring
    rw [h1]
    exact inv_anti₀ (by positivity) hz
  have h1 := hC _ hmem
  rw [Function.update_of_ne (inv_ne_zero hzne)] at h1
  have h2 : ‖G z‖ ≤ C / ‖z‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h1
    simp only [hg, inv_inv, norm_div, norm_pow, norm_inv]
    field_simp
  refine le_trans ?_ h2
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h3 : fderiv ℝ μ z v = (G z * v).re := by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    have h4 : fderiv ℝ μ z v =
        v.re * fderiv ℝ μ z 1 + v.im * fderiv ℝ μ z Complex.I := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [h4]
    simp [hG, Complex.mul_re]
    ring
  rw [h3, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_mul_le _ _)

/-- Energy is integrable if the gradient is of order the inverse square far away. -/
theorem integrable_energy_far {f : ℂ → ℝ} (hf : smooth f) {C R : ℝ}
    (h : ∀ z : ℂ, R ≤ ‖z‖ → ‖fderiv ℝ f z‖ ≤ C / ‖z‖ ^ 2) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
  have hcont : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 :=
    ((hf.continuous_fderiv (by simp)).norm).pow 2
  set R' : ℝ := max R 1 with hR'
  have h1 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (closedBall (0 : ℂ) R') :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (closedBall (0 : ℂ) R')ᶜ := by
    have hi : Integrable fun z : ℂ => (16 * C ^ 2) * (1 + ‖z‖) ^ (-(4 : ℝ)) :=
      (integrable_one_add_norm (E := ℂ) (μ := volume) (r := 4)
        (by rw [Complex.finrank_real_complex]; norm_num)).const_mul _
    refine Integrable.mono' hi.integrableOn hcont.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem isClosed_closedBall.measurableSet.compl fun z hz => ?_
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_right R 1).trans hz.le
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le one_pos hz1
    have h3 := h z ((le_max_left R 1).trans hz.le)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h4 : ‖fderiv ℝ f z‖ ^ 2 ≤ (C / ‖z‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    refine h4.trans ?_
    have h5 : (1 + ‖z‖) ^ (-(4 : ℝ)) = ((1 + ‖z‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [h5, div_pow, ← pow_mul, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (1 + ‖z‖) ^ 4 ≤ 16 * ‖z‖ ^ 4 := by
      have : (1 + ‖z‖) ^ 4 ≤ (2 * ‖z‖) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      linarith [this, (by ring : (2 * ‖z‖) ^ 4 = 16 * ‖z‖ ^ 4)]
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg C)
    linarith [h7, (by ring : 16 * C ^ 2 * ‖z‖ ^ (2 * 2) = C ^ 2 * (16 * ‖z‖ ^ 4))]
  have h3 := h1.union h2
  rwa [union_compl_self, integrableOn_univ] at h3

/-- **The mean is grounded.** Off a compact set `K`, a harmonic `μ` with a value at infinity pairs
with a test function as `v` plus the cut-off difference plus the Green potential of its
Laplacian. -/
theorem plane_identity {K : Set ℂ} (hKc : IsClosed K) (hKb : Bornology.IsBounded K)
    {A : Window} (hAK : (A : Set ℂ) = Kᶜ) (hA : ZBAdmissible A) {μ : ℂ → ℝ}
    (hμ : ∀ z ∉ K, InnerProductSpace.HarmonicAt μ z) {L : ℝ}
    (hL : Tendsto μ (cocompact ℂ) (𝓝 L)) (v : ℝ) {ψ : ℂ → ℝ} (hψ : smooth ψ)
    (hψc : HasCompactSupport ψ) {V : Set ℂ} (hV : IsOpen V) (hKV : K ⊆ V)
    (hψV : EqOn ψ (fun _ => 1) V) (φ : PlaneTest) (hφ : tsupport φ ⊆ Kᶜ) :
    ∫ z, μ z * φ z = against (fun y => v + ψ y * (μ y - v)) φ
      + greenCov (A : Set ℂ) (Kᶜ.indicator fun y => -negLap (fun z => ψ z * (μ z - v)) y) φ := by
  set f : ℂ → ℝ := fun z => (1 - ψ z) * (μ z - v) with hf
  have hfV : ∀ z ∈ V, f =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    refine eventually_of_mem (hV.mem_nhds hz) fun y hy => ?_
    simp [hf, hψV hy]
  have hμs : ∀ z ∉ K, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ z := fun z hz =>
    (_root_.HarmonicAt.analyticAt (hμ z hz)).contDiffAt
  have hfs : smooth f := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ V
    · exact contDiffAt_const.congr_of_eventuallyEq (hfV z hz)
    · have hzK : z ∉ K := fun h => hz (hKV h)
      exact (contDiffAt_const.sub hψ.contDiffAt).mul ((hμs z hzK).sub contDiffAt_const)
  have hfA : tsupport f ⊆ (A : Set ℂ) := by
    rw [hAK]
    have h1 : Function.support f ⊆ Vᶜ := by
      intro z hz hzV
      exact hz (by simp [hf, hψV hzV])
    exact (closure_minimal h1 hV.isClosed_compl).trans (compl_subset_compl.2 hKV)
  have hψ0 : ∀ᶠ z in cocompact ℂ, ψ z = 0 := by
    have h := hψc.isCompact.compl_mem_cocompact
    filter_upwards [h] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hftend : Tendsto f (cocompact ℂ) (𝓝 (L - v)) := by
    refine (hL.sub_const v).congr' ?_
    filter_upwards [hψ0] with z hz
    simp [hf, hz]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, |f z| ≤ B := by
    have h1 : ∀ᶠ z in cocompact ℂ, |f z| ≤ |L - v| + 1 :=
      hftend.abs.eventually (eventually_le_nhds (lt_add_one _))
    obtain ⟨T, hT, hTsub⟩ := mem_cocompact.1 h1
    obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn hfs.continuous.continuousOn
    refine ⟨max B (|L - v| + 1), fun z => ?_⟩
    by_cases hz : z ∈ T
    · exact (le_of_eq (Real.norm_eq_abs _).symm).trans ((hB z hz).trans (le_max_left _ _))
    · exact (hTsub hz : |f z| ≤ |L - v| + 1).trans (le_max_right _ _)
  have hE : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
    obtain ⟨R1, hR1⟩ := (hKb.union hψc.isCompact.isBounded).subset_closedBall (0 : ℂ)
    have hfar : ∀ z : ℂ, R1 < ‖z‖ → z ∉ K ∧ z ∉ tsupport ψ := by
      intro z hz
      constructor <;> intro h
      · exact absurd (mem_closedBall_zero_iff.1 (hR1 (Or.inl h))) (not_le.2 hz)
      · exact absurd (mem_closedBall_zero_iff.1 (hR1 (Or.inr h))) (not_le.2 hz)
    obtain ⟨C, R, -, hCR⟩ := grad_decay (μ := μ) (R0 := R1) (fun z hz => hμ z (hfar z hz).1) hL
    refine integrable_energy_far hfs (C := C) (R := max R (R1 + 1)) fun z hz => ?_
    have hz1 : R1 < ‖z‖ := lt_of_lt_of_le (lt_add_one R1) ((le_max_right _ _).trans hz)
    have h1 : f =ᶠ[𝓝 z] fun y => μ y - v := by
      have h2 := (isClosed_tsupport ψ).isOpen_compl.mem_nhds (hfar z hz1).2
      refine eventually_of_mem h2 fun y hy => ?_
      simp [hf, image_eq_zero_of_notMem_tsupport hy]
    rw [h1.fderiv_eq, fderiv_sub_const]
    exact hCR z ((le_max_left _ _).trans hz)
  have hlap : ∀ z, negLap f z =
      Kᶜ.indicator (fun y => -negLap (fun z => ψ z * (μ z - v)) y) z := by
    intro z
    by_cases hzK : z ∈ K
    · rw [indicator_of_notMem (by simpa using hzK)]
      have h1 := hfV z (hKV hzK)
      have h2 : ∀ w : ℂ, d2 f w z = d2 (fun _ => (0 : ℝ)) w z := by
        intro w
        have h3 : (fun x => fderiv ℝ f x w) =ᶠ[𝓝 z] fun x => fderiv ℝ (fun _ : ℂ => (0 : ℝ)) x w :=
          h1.fderiv.mono fun x hx => by
            show fderiv ℝ f x w = _
            rw [hx]
        unfold d2
        rw [h3.fderiv_eq]
      unfold negLap
      rw [h2, h2]
      simp [d2]
    · rw [indicator_of_mem (by simpa using hzK)]
      have hopen : Kᶜ ∈ 𝓝 z := hKc.isOpen_compl.mem_nhds hzK
      -- the two pieces of `f` near `z`
      have hμ2 : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => μ y - v) x :=
        eventually_of_mem hopen fun x hx => (hμs x hx).sub contDiffAt_const
      have ha : ∀ᶠ x in 𝓝 z,
          ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ψ y * (μ y - v)) x :=
        hμ2.mono fun x hx => hψ.contDiffAt.mul hx
      have hsub : f = fun y => (μ y - v) - ψ y * (μ y - v) := by
        funext y
        simp only [hf]
        ring
      have h2 : ∀ w : ℂ, d2 f w z =
          d2 (fun y => μ y - v) w z - d2 (fun y => ψ y * (μ y - v)) w z := by
        intro w
        have h3 : (fun x => fderiv ℝ f x w) =ᶠ[𝓝 z] fun x =>
            fderiv ℝ (fun y => μ y - v) x w - fderiv ℝ (fun y => ψ y * (μ y - v)) x w := by
          filter_upwards [hμ2, ha] with x hx hy
          rw [hsub, fderiv_fun_sub (hx.differentiableAt (by simp))
            (hy.differentiableAt (by simp))]
          rfl
        have h4 : ∀ (a : ℂ → ℝ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a z →
            DifferentiableAt ℝ (fun x => fderiv ℝ a x w) z := by
          intro a haa
          have h5 : ContDiffAt ℝ 1 (fderiv ℝ a) z := haa.fderiv_right (WithTop.coe_le_coe.2 le_top)
          exact (h5.differentiableAt one_ne_zero).clm_apply (differentiableAt_const w)
        unfold d2
        rw [h3.fderiv_eq, fderiv_fun_sub (h4 _ hμ2.self_of_nhds) (h4 _ ha.self_of_nhds)]
        rfl
      have h6 : negLap (fun y => μ y - v) z = 0 := by
        have hh : InnerProductSpace.HarmonicAt (fun y => μ y - v) z :=
          (hμ z hzK).sub (InnerProductSpace.harmonicAt_const v)
        exact negLap_harmonic hh
      unfold negLap at h6 ⊢
      rw [h2, h2]
      have h7 : d2 (fun y => μ y - v) 1 z + d2 (fun y => μ y - v) Complex.I z = 0 := by
        have hπ : (2 : ℝ) * π ≠ 0 := by positivity
        field_simp at h6
        linarith
      have h8 : d2 (fun y => μ y - v) 1 z = -d2 (fun y => μ y - v) Complex.I z := by linarith
      rw [h8]
      ring
  have hsmoothlap : smooth fun z => negLap f z :=
    contDiff_iff_contDiffAt.2 fun z => contDiffAt_negLap hfs.contDiffAt
  have hcomp : HasCompactSupport fun z => negLap f z := by
    refine HasCompactSupport.intro (hψc.isCompact.union (hψc.isCompact)) fun z hz => ?_
    rw [union_self] at hz
    have h1 : (fun z => ψ z * (μ z - v)) =ᶠ[𝓝 z] fun _ => 0 := by
      refine eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hz) fun y hy => ?_
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hlap z]
    refine indicator_apply_eq_zero.2 fun _ => ?_
    have h2 : ∀ w : ℂ, d2 (fun z => ψ z * (μ z - v)) w z = d2 (fun _ => (0 : ℝ)) w z := by
      intro w
      have h3 : (fun x => fderiv ℝ (fun z => ψ z * (μ z - v)) x w) =ᶠ[𝓝 z]
          fun x => fderiv ℝ (fun _ : ℂ => (0 : ℝ)) x w :=
        h1.fderiv.mono fun x hx => by
          show fderiv ℝ (fun z => ψ z * (μ z - v)) x w = _
          rw [hx]
      unfold d2
      rw [h3.fderiv_eq]
    unfold negLap
    rw [h2, h2]
    simp [d2]
  have hlapA : tsupport (fun z => negLap f z) ⊆ (A : Set ℂ) := by
    refine subset_trans ?_ hfA
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
    by_contra h
    apply hz
    have h1 : f =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
    have h2 : ∀ w : ℂ, d2 f w z = d2 (fun _ => (0 : ℝ)) w z := by
      intro w
      have h3 : (fun x => fderiv ℝ f x w) =ᶠ[𝓝 z] fun x => fderiv ℝ (fun _ : ℂ => (0 : ℝ)) x w :=
        h1.fderiv.mono fun x hx => by
          show fderiv ℝ f x w = _
          rw [hx]
      unfold d2
      rw [h3.fderiv_eq]
    show negLap f z = 0
    unfold negLap
    rw [h2, h2]
    simp [d2]
  set Φ : Test A := ⟨fun z => negLap f z, hsmoothlap, hcomp, hlapA⟩ with hΦ
  set φA : Test A := ⟨φ, φ.contDiff, φ.hasCompactSupport, by rw [hAK]; exact hφ⟩ with hφA
  have hgreen := greenCov_lap_energy hA hfs hfA hB hE Φ (fun z => rfl) φA
  have h1 : (Kᶜ.indicator fun y => -negLap (fun z => ψ z * (μ z - v)) y) = (Φ : ℂ → ℝ) :=
    funext fun z => (hlap z).symm
  have h2 : (φA : ℂ → ℝ) = φ := rfl
  rw [h2] at hgreen
  have hgreen' : greenCov (A : Set ℂ) (Φ : ℂ → ℝ) φ = ∫ z, f z * φ z := hgreen
  rw [h1, hgreen']
  have hfφ : Integrable fun z => f z * φ z :=
    (hfs.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mul_left)
  have hμφ : Integrable fun z => μ z * φ z := by
    have hcont : Continuous fun z => μ z * φ z := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · exact ((hμs z (hφ hz)).continuousAt).mul φ.continuous.continuousAt
      · have h3 : (fun z => μ z * φ z) =ᶠ[𝓝 z] fun _ => 0 :=
          (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun x hx => by
            show μ x * φ x = 0
            rw [hx]
            simp
        exact continuousAt_const.congr h3.symm
    exact hcont.integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)
  have h4 : against (fun y => v + ψ y * (μ y - v)) φ = ∫ z, (μ z * φ z - f z * φ z) := by
    unfold against
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hf]
    ring
  rw [h4, integral_sub hμφ hfφ]
  ring

end IGBlueprint.PrintedP5
