import IGBlueprint.Lib.N80_2FinDefs
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N79_2EdgeArg

/-!
# Node 80.2: `pieceMean`, part 1: Dirichlet problem of the disk, functions of the strip

The proofs are those of the other group (`80.2/P25_pieceMean.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

section MeanTools1
open IGBlueprint.Lib.N79_2

/-- The point of the unit circle at angle `t`. -/
def um (t : ℝ) : ℂ := circleMap 0 1 t

lemma norm_um (t : ℝ) : ‖um t‖ = 1 := by simp [um]

lemma continuous_um : Continuous um := continuous_circleMap 0 1

lemma um_sub_ne {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : um t - z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h, norm_um] at hz
  exact lt_irrefl _ hz

/-- The Poisson kernel of the unit disk. -/
def pk (z : ℂ) (t : ℝ) : ℝ := (1 - ‖z‖ ^ 2) / ‖um t - z‖ ^ 2

lemma pk_eq (z : ℂ) (t : ℝ) : ((um t + z) / (um t - z)).re = pk z t := by
  unfold pk
  have h1 : (um t).re * (um t).re + (um t).im * (um t).im = 1 := by
    have := Complex.sq_norm (um t)
    rw [norm_um, Complex.normSq_apply] at this
    linarith
  rw [Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  linear_combination h1

lemma pk_nonneg {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : 0 ≤ pk z t := by
  unfold pk
  have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
  exact div_nonneg (by linarith) (sq_nonneg _)

lemma continuous_pk {z : ℂ} (hz : ‖z‖ < 1) : Continuous (pk z) := by
  unfold pk
  refine continuous_const.div ((continuous_um.sub continuous_const).norm.pow 2) fun t => ?_
  exact pow_ne_zero _ (norm_ne_zero_iff.2 (um_sub_ne hz t))

lemma ii_bdd {u : ℝ → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ t, |u t| ≤ C) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hu.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using hC t)

/-- The Dirichlet problem on the unit disk for bounded measurable data. -/
theorem disk_dirichlet {G : ℂ → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ ζ, |G ζ| ≤ C) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, |h z| ≤ C) ∧
      ∀ ζ₀ ∈ sphere (0:ℂ) 1, ContinuousWithinAt G (sphere 0 1) ζ₀ →
        Tendsto h (𝓝[ball 0 1] ζ₀) (𝓝 (G ζ₀)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hgm : Measurable fun t => G (um t) := hG.comp continuous_um.measurable
  have hgi : IntervalIntegrable (fun t => (G (um t) : ℂ)) volume 0 (2 * π) := by
    have h := ii_bdd hgm (fun t => hC (um t)) 0 (2 * π)
    exact ⟨Integrable.ofReal h.1, Integrable.ofReal h.2⟩
  set Φ : ℂ → ℂ := fun w =>
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - w)⁻¹ • (G ζ : ℂ) with hΦ
  set c : ℂ := (2 * π : ℂ)⁻¹ * ∫ t in (0:ℝ)..2 * π, (G (um t) : ℂ) with hc
  set h : ℂ → ℝ := fun z => (2 * Φ z - c).re with hh
  have hΦa : AnalyticOnNhd ℂ Φ (ball 0 1) := by
    have hps := hasFPowerSeriesOn_cauchy_integral (f := fun ζ => (G ζ : ℂ)) (c := 0)
      (R := 1) hgi one_pos
    have := hps.analyticOnNhd
    rw [Metric.eball_coe] at this
    simpa [hΦ] using this
  have hJ {z : ℂ} (hz : ‖z‖ < 1) :
      ∫ t in (0:ℝ)..2 * π, um t / (um t - z) * (G (um t) : ℂ) = (2 * π : ℂ) * Φ z := by
    have h1 : (∮ ζ in C(0, 1), (ζ - z)⁻¹ • (G ζ : ℂ)) =
        Complex.I * ∫ t in (0:ℝ)..2 * π, um t / (um t - z) * (G (um t) : ℂ) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [deriv_circleMap, smul_eq_mul, um]
      ring
    simp only [hΦ]
    rw [h1, smul_eq_mul]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hrep {z : ℂ} (hz : ‖z‖ < 1) :
      ∫ t in (0:ℝ)..2 * π, pk z t * G (um t) = 2 * π * h z := by
    have hf : Continuous fun t => um t / (um t - z) :=
      continuous_um.div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have hf2 : Continuous fun t => (um t + z) / (um t - z) :=
      (continuous_um.add continuous_const).div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have i1 := hgi.continuousOn_mul hf.continuousOn
    have i2 := hgi.continuousOn_mul hf2.continuousOn
    have h2 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) * (G (um t) : ℂ) =
        (2 * π : ℂ) * (2 * Φ z - c) := by
      have h3 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) * (G (um t) : ℂ) =
          ∫ t in (0:ℝ)..2 * π, (2 * (um t / (um t - z) * (G (um t) : ℂ)) - (G (um t) : ℂ)) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have := um_sub_ne hz t
        field_simp
        ring
      rw [h3, intervalIntegral.integral_sub (i1.const_mul 2) hgi,
        intervalIntegral.integral_const_mul, hJ hz, hc]
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    have h4 := Complex.reCLM.intervalIntegral_comp_comm i2
    simp only [Complex.reCLM_apply] at h4
    rw [h2] at h4
    have h5 : ((2 * π : ℂ) * (2 * Φ z - c)).re = 2 * π * h z := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [h5] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.re_mul_ofReal, pk_eq]
  have hipk {z : ℂ} (hz : ‖z‖ < 1) : IntervalIntegrable (pk z) volume 0 (2 * π) :=
    (continuous_pk hz).intervalIntegrable _ _
  have hmass {z : ℂ} (hz : ‖z‖ < 1) : ∫ t in (0:ℝ)..2 * π, pk z t = 2 * π := by
    have hf2 : Continuous fun t => (um t + z) / (um t - z) :=
      (continuous_um.add continuous_const).div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have hf : Continuous fun t => um t / (um t - z) :=
      continuous_um.div (continuous_um.sub continuous_const) (um_sub_ne hz)
    have h1 : ∫ t in (0:ℝ)..2 * π, um t / (um t - z) = (2 * π : ℂ) := by
      have h2 : (∮ ζ in C(0, 1), (ζ - z)⁻¹) =
          Complex.I * ∫ t in (0:ℝ)..2 * π, um t / (um t - z) := by
        rw [circleIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [deriv_circleMap, smul_eq_mul, um]
        ring
      rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hz)] at h2
      have h3 := mul_left_cancel₀ Complex.I_ne_zero
        (show Complex.I * (2 * π : ℂ) = Complex.I * ∫ t in (0:ℝ)..2 * π, um t / (um t - z) by
          rw [← h2]; ring)
      exact h3.symm
    have h6 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) = (2 * π : ℂ) := by
      have h3 : ∫ t in (0:ℝ)..2 * π, (um t + z) / (um t - z) =
          ∫ t in (0:ℝ)..2 * π, (2 * (um t / (um t - z)) - 1) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have := um_sub_ne hz t
        field_simp
        ring
      rw [h3, intervalIntegral.integral_sub ((hf.intervalIntegrable _ _).const_mul 2)
          intervalIntegrable_const, intervalIntegral.integral_const_mul, h1,
        intervalIntegral.integral_const]
      simp
      ring
    have h4 := Complex.reCLM.intervalIntegral_comp_comm (hf2.intervalIntegrable (μ := volume) 0 (2 * π))
    simp only [Complex.reCLM_apply] at h4
    rw [h6] at h4
    simp only [pk_eq] at h4
    rw [h4]
    simp
  have hipkG {z : ℂ} (hz : ‖z‖ < 1) :
      IntervalIntegrable (fun t => pk z t * G (um t)) volume 0 (2 * π) :=
    (ii_bdd hgm (fun t => hC _) _ _).continuousOn_mul (continuous_pk hz).continuousOn
  have h2π : (0:ℝ) ≤ 2 * π := by positivity
  refine ⟨h, fun z hz => ?_, fun z hz => ?_, fun ζ₀ hζ₀ hcont => ?_⟩
  · have ha : AnalyticAt ℂ (fun z => 2 * Φ z - c) z :=
      (analyticAt_const.mul (hΦa z hz)).sub analyticAt_const
    exact ha.harmonicAt_re
  · have hz' : ‖z‖ < 1 := by simpa using hz
    have h1 : ‖∫ t in (0:ℝ)..2 * π, pk z t * G (um t)‖ ≤ ∫ t in (0:ℝ)..2 * π, pk z t * C := by
      refine intervalIntegral.norm_integral_le_of_norm_le h2π
        (Eventually.of_forall fun t _ => ?_) ((hipk hz').mul_const C)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pk_nonneg hz' t)]
      exact mul_le_mul_of_nonneg_left (hC _) (pk_nonneg hz' t)
    rw [hrep hz', intervalIntegral.integral_mul_const, hmass hz', Real.norm_eq_abs, abs_mul,
      abs_of_nonneg h2π] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 4) (by linarith)
    refine ⟨min (δ / 2) (ε * δ ^ 2 / (64 * (C + 1))), lt_min (by linarith) (by positivity),
      fun {z} hz hd => ?_⟩
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hd1 : dist z ζ₀ < δ / 2 := hd.trans_le (min_le_left _ _)
    have hd2 : dist z ζ₀ < ε * δ ^ 2 / (64 * (C + 1)) := hd.trans_le (min_le_right _ _)
    have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by
      have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz'.le
      linarith
    set E : ℝ := 8 * C * (1 - ‖z‖ ^ 2) / δ ^ 2 with hE
    have hE0 : 0 ≤ E := by positivity
    have hpt (t : ℝ) : ‖pk z t * (G (um t) - G ζ₀)‖ ≤ pk z t * (ε / 4) + E := by
      have hp := pk_nonneg hz' t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      by_cases hn : dist (um t) ζ₀ < δ
      · have := hGδ (show um t ∈ sphere (0:ℂ) 1 by simp [norm_um]) hn
        rw [Real.dist_eq] at this
        have := mul_le_mul_of_nonneg_left this.le hp
        linarith
      · have hfar : δ / 2 ≤ ‖um t - z‖ := by
          have h3 := dist_triangle (um t) z ζ₀
          rw [dist_eq_norm (um t) z] at h3
          have := not_lt.1 hn
          linarith
        have h4 : pk z t ≤ (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 := by
          unfold pk
          refine div_le_div_of_nonneg_left h1z (by positivity) ?_
          exact pow_le_pow_left₀ (by positivity) hfar 2
        have h5 : |G (um t) - G ζ₀| ≤ 2 * C := by
          refine (abs_sub _ _).trans ?_
          linarith [hC (um t), hC ζ₀]
        have h6 := mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
        have h7 : (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 * (2 * C) = E := by
          rw [hE]; field_simp; ring
        have : 0 ≤ pk z t * (ε / 4) := mul_nonneg hp (by linarith)
        linarith
    have h1 : ‖∫ t in (0:ℝ)..2 * π, pk z t * (G (um t) - G ζ₀)‖ ≤
        ∫ t in (0:ℝ)..2 * π, (pk z t * (ε / 4) + E) :=
      intervalIntegral.norm_integral_le_of_norm_le h2π (Eventually.of_forall fun t _ => hpt t)
        (((hipk hz').mul_const _).add intervalIntegrable_const)
    have h8 : ∫ t in (0:ℝ)..2 * π, pk z t * (G (um t) - G ζ₀) = 2 * π * (h z - G ζ₀) := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub (hipkG hz') ((hipk hz').mul_const _), hrep hz',
        intervalIntegral.integral_mul_const, hmass hz']
    have h9 : ∫ t in (0:ℝ)..2 * π, (pk z t * (ε / 4) + E) = 2 * π * (ε / 4 + E) := by
      rw [intervalIntegral.integral_add ((hipk hz').mul_const _) intervalIntegrable_const,
        intervalIntegral.integral_mul_const, hmass hz', intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [h8, h9, Real.norm_eq_abs, abs_mul, abs_of_nonneg h2π] at h1
    have h10 : |h z - G ζ₀| ≤ ε / 4 + E := le_of_mul_le_mul_left h1 (by positivity)
    have h11 : 1 - ‖z‖ ^ 2 ≤ 2 * dist z ζ₀ := by
      have h12 : 1 - ‖z‖ ≤ dist z ζ₀ := by
        have h13 := norm_sub_norm_le ζ₀ z
        rw [show ‖ζ₀‖ = 1 by simpa using hζ₀, ← dist_eq_norm, dist_comm] at h13
        exact h13
      nlinarith [norm_nonneg z]
    have h14 : E ≤ ε / 4 := by
      rw [hE, div_le_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hd2
      have h15 : 8 * C * (1 - ‖z‖ ^ 2) ≤ 8 * C * (2 * dist z ζ₀) :=
        mul_le_mul_of_nonneg_left h11 (by positivity)
      nlinarith [dist_nonneg (x := z) (y := ζ₀)]
    rw [Real.dist_eq]
    linarith

end MeanTools1

section MeanTools2
open IGBlueprint.Lib.N79_2

/-- The Poisson integral of the left edge has its data as a two variable limit. -/
theorem tendsto2_V {m : ℝ} (hm : 0 < m) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, |g s| ≤ C) {y : ℝ} (hc : ContinuousAt g y) :
    Tendsto (V m g) (𝓝[strip m] ((y:ℂ) * Complex.I)) (𝓝 (g y)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hc (ε / 4) (by linarith)
  set ψ : ℝ → ℝ := fun u => if |u| < δ / 2 then ε / 4 else 2 * C with hψ
  have hψm : Measurable ψ :=
    Measurable.ite (measurableSet_lt measurable_id.norm measurable_const) measurable_const
      measurable_const
  have hψb (s : ℝ) : |ψ s| ≤ ε / 4 + 2 * C := by
    simp only [hψ]
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hψ0 : ψ 0 = ε / 4 := by
    simp only [hψ, abs_zero]
    exact if_pos (by linarith)
  have hψc : ContinuousAt ψ 0 := by
    have h : ψ =ᶠ[𝓝 0] fun _ => ε / 4 := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hδ)] with u hu
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hu
      exact if_pos hu
    exact (continuousAt_congr h).2 continuousAt_const
  have ht := tendsto_V hm hψm hψb hψc
  rw [hψ0] at ht
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, V m ψ (x + (0:ℝ) * Complex.I) < ε / 2 :=
    ht.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min (δ / 2) (min b (ε * m / (2 * (C + 1)))),
    lt_min (by linarith) (lt_min hb (by positivity)), fun {w} hw hd => ?_⟩
  have hw' : w.re ∈ Ioo 0 m := hw
  have hd1 : dist w ((y:ℂ) * Complex.I) < δ / 2 := hd.trans_le (min_le_left _ _)
  have hd2 : dist w ((y:ℂ) * Complex.I) < b :=
    hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : dist w ((y:ℂ) * Complex.I) < ε * m / (2 * (C + 1)) :=
    hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hre : w.re ≤ dist w ((y:ℂ) * Complex.I) := by
    have h1 := Complex.abs_re_le_norm (w - (y:ℂ) * Complex.I)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at h1
    rw [dist_eq_norm]
    exact (le_abs_self _).trans h1
  have him : |w.im - y| ≤ dist w ((y:ℂ) * Complex.I) := by
    have h1 := Complex.abs_im_le_norm (w - (y:ℂ) * Complex.I)
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h1
    rw [dist_eq_norm]
    exact h1
  set x := w.re with hx
  set t := w.im with htdef
  have hxm : x ∈ Ioo 0 m := hw'
  have hsm : V m ψ (x + (0:ℝ) * Complex.I) < ε / 2 := hsub ⟨hxm.1, hre.trans_lt hd2⟩
  have hPi : Integrable (fun s => P m x (t - s)) := (integrable_P hm hxm).comp_sub_left t
  have hPg : Integrable (fun s => P m x (t - s) * g s) := integrable_V hm hxm t hg hC
  have hPψ : Integrable (fun s => P m x (t - s) * ψ (s - t)) :=
    integrable_V hm hxm t (hψm.comp (measurable_id.sub_const t)) (fun s => hψb _)
  have hmass : ∫ s, P m x (t - s) = 1 - x / m := by
    rw [integral_sub_left_eq_self (P m x) volume t, integral_P hm hxm]
  have hVψ : V m ψ (x + (0:ℝ) * Complex.I) = ∫ s, P m x (t - s) * ψ (s - t) := by
    have h1 : (x + ((0:ℝ):ℂ) * Complex.I).re = x := by simp
    have h2 : (x + ((0:ℝ):ℂ) * Complex.I).im = 0 := by simp
    unfold V
    rw [h1, h2]
    rw [← integral_sub_right_eq_self (fun s => P m x (0 - s) * ψ s) t]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [zero_sub, neg_sub]
  have hV : V m g w = ∫ s, P m x (t - s) * g s := rfl
  have h1 : |V m g w - g y * (1 - x / m)| ≤ V m ψ (x + (0:ℝ) * Complex.I) := by
    have h2 : V m g w - g y * (1 - x / m) = ∫ s, P m x (t - s) * (g s - g y) := by
      simp only [mul_sub]
      rw [integral_sub hPg (hPi.mul_const _), integral_mul_const, hmass, hV, mul_comm (g y)]
      ring
    rw [h2, hVψ, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hPψ (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P_nonneg hm hxm _)]
    refine mul_le_mul_of_nonneg_left ?_ (P_nonneg hm hxm _)
    simp only [hψ]
    split_ifs with h
    · have h3 : dist s y < δ := by
        rw [Real.dist_eq]
        have h4 := abs_sub_le s t y
        have h5 := him.trans_lt hd1
        linarith
      have := hgδ h3
      rw [Real.dist_eq] at this
      exact this.le
    · refine (abs_sub _ _).trans ?_
      linarith [hC s, hC y]
  have h6 : |g y| * (x / m) < ε / 2 := by
    have h7 : x < ε * m / (2 * (C + 1)) := hre.trans_lt hd3
    rw [lt_div_iff₀ (by positivity)] at h7
    have h8 : |g y| * (x / m) ≤ C * (x / m) :=
      mul_le_mul_of_nonneg_right (hC y) (div_nonneg hxm.1.le hm.le)
    refine h8.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ hm]
    nlinarith [hxm.1]
  have h9 : |g y * (1 - x / m) - g y| = |g y| * (x / m) := by
    rw [show g y * (1 - x / m) - g y = -(g y * (x / m)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (div_nonneg hxm.1.le hm.le)]
  rw [Real.dist_eq]
  have h10 := abs_sub_le (V m g w) (g y * (1 - x / m)) (g y)
  linarith

/-- The Dirichlet problem on the strip, with a two variable limit at the right edge. -/
theorem strip2 {m : ℝ} (hm : 0 < m) {gL gR : ℝ → ℝ} (hL : Measurable gL)
    (hR : Measurable gR) {C : ℝ} (hbL : ∀ s, |gL s| ≤ C) (hbR : ∀ s, |gR s| ≤ C) {T : ℝ}
    (hpL : Function.Periodic gL T) (hpR : Function.Periodic gR T) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u (strip m) ∧
      (∀ z, u (z + T * Complex.I) = u z) ∧ (∀ z ∈ strip m, |u z| ≤ C) ∧
      (∀ y, ContinuousAt gL y →
        Tendsto (fun x : ℝ => u (x + y * Complex.I)) (𝓝[>] 0) (𝓝 (gL y))) ∧
      (∀ y, ContinuousAt gR y →
        Tendsto u (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 (gR y))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbL 0)
  set h : ℝ → ℝ := fun s => gR (-s) with hh
  have hh1 : Measurable h := hR.comp measurable_neg
  have hh2 : ∀ s, |h s| ≤ C := fun s => hbR _
  have hh3 : Function.Periodic h T := fun s => by
    simp only [hh]
    rw [neg_add, ← sub_eq_add_neg]
    exact hpR.sub_eq _
  have hmem {z : ℂ} (hz : z.re ∈ Ioo 0 m) : ((m : ℂ) - z).re ∈ Ioo 0 m := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hrefl : InnerProductSpace.HarmonicOnNhd (fun z => V m h ((m : ℂ) - z)) (strip m) := by
    intro z hz
    have hU : IsOpen (strip m) := isOpen_strip m
    have ha : AnalyticAt ℂ (fun z => F m h ((m : ℂ) - z)) z := by
      refine DifferentiableOn.analyticAt (s := strip m) (fun v hv => ?_) (hU.mem_nhds hz)
      exact ((differentiableAt_F hm (hmem hv) hh1 hh2).comp v
        (differentiableAt_id.const_sub _)).differentiableWithinAt
    have ha' := ha.harmonicAt_re.const_smul (c := (2 * m)⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha'
    filter_upwards [hU.mem_nhds hz] with v hv
    change (2 * m)⁻¹ * (F m h ((m : ℂ) - v)).re = V m h ((m : ℂ) - v)
    rw [re_F hm (hmem hv) hh1 hh2, inv_mul_cancel_left₀ (mul_pos two_pos hm).ne']
  have hbd {z : ℂ} (hz : z.re ∈ Ioo 0 m) : |V m h ((m : ℂ) - z)| ≤ C * (z.re / m) := by
    have := abs_V_le hm (hmem hz) hh2
    rw [Complex.sub_re, Complex.ofReal_re, sub_div, div_self hm.ne', sub_sub_cancel] at this
    exact this
  refine ⟨fun z => V m gL z + V m h ((m : ℂ) - z),
    fun z hz => (harmonicOnNhd_V hm hL hbL z hz).add (hrefl z hz), fun z => ?_, fun z hz => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · have h2 : (m : ℂ) - (z + T * Complex.I) + T * Complex.I = (m : ℂ) - z := by ring
    have h3 := V_periodic (m := m) hh3 ((m : ℂ) - (z + T * Complex.I))
    rw [h2] at h3
    dsimp only
    rw [V_periodic hpL, ← h3]
  · have h1 := abs_V_le hm hz hbL
    have h2 := hbd hz
    refine (abs_add_le _ _).trans ?_
    have hz' : z.re ∈ Ioo 0 m := hz
    nlinarith
  · have hzero : Tendsto (fun x : ℝ => V m h ((m : ℂ) - (x + y * Complex.I))) (𝓝[>] 0) (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => C * (x / m)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun x : ℝ => C * (x / m) := by fun_prop
        have h0 := hc.tendsto 0
        simp only [zero_div, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      have h := hbd (z := x + y * Complex.I) (by simpa using hx)
      simpa using h
    have := (tendsto_V hm hL hbL hy).add hzero
    rwa [add_zero] at this
  · have hzero : Tendsto (V m gL) (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 0) := by
      have hlin : Tendsto (fun w : ℂ => C * (1 - w.re / m))
          (𝓝[strip m] ((m:ℂ) + y * Complex.I)) (𝓝 0) := by
        have hc : Continuous fun w : ℂ => C * (1 - w.re / m) := by
          have := Complex.continuous_re
          fun_prop
        have h0 := hc.tendsto ((m:ℂ) + y * Complex.I)
        have h1 : ((m:ℂ) + y * Complex.I).re = m := by simp
        rw [h1, div_self hm.ne', sub_self, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact abs_V_le hm hw hbL
    have hsub : Tendsto (fun w : ℂ => (m:ℂ) - w) (𝓝[strip m] ((m:ℂ) + y * Complex.I))
        (𝓝[strip m] (((-y : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 := (continuous_const.sub continuous_id : Continuous fun w : ℂ => (m:ℂ) - w).tendsto
          ((m:ℂ) + y * Complex.I)
        have h1 : (m:ℂ) - ((m:ℂ) + y * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simp only [Pi.sub_apply, id_eq, h1] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact hmem hw
    have hcont : ContinuousAt h (-y) := by
      have h1 : ContinuousAt gR (- -y) := by rwa [neg_neg]
      exact h1.comp continuousAt_neg
    have hmain := (tendsto2_V hm hh1 hh2 hcont).comp hsub
    rw [show h (-y) = gR y by simp only [hh, neg_neg]] at hmain
    have := hzero.add hmain
    rwa [zero_add] at this

end MeanTools2

section MeanTools3
open IGBlueprint.Lib.N79_2

/-- A holomorphic function on a vertical strip has a primitive. -/
theorem strip_primitive {p q : ℝ} (hpq : p < q) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z : ℂ | z.re ∈ Ioo p q}) :
    ∃ Φ : ℂ → ℂ, ∀ v ∈ {z : ℂ | z.re ∈ Ioo p q}, HasDerivAt Φ (g v) v := by
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo p q} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hqp : 0 < q - p := by linarith
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hqp' : ((q - p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hqp.ne'
  set k : ℂ := ((q - p : ℝ) : ℂ) / (π * Complex.I) with hk
  set c : ℂ := π * Complex.I / ((q - p : ℝ) : ℂ) with hcdef
  have hkc : k * c = 1 := by
    rw [hk, hcdef]; field_simp
  have hc_eq : c = ((π / (q - p) : ℝ) : ℂ) * Complex.I := by
    rw [hcdef]; push_cast; ring
  have hk_eq : k = -(((q - p) / π : ℝ) : ℂ) * Complex.I := by
    rw [hk]; push_cast; field_simp; rw [Complex.I_sq]; ring
  set M : ℂ → ℂ := fun z => Complex.I * ((1 + z) / (1 - z)) with hM
  set σ : ℂ → ℂ := fun z => (p:ℂ) + k * Complex.log (M z) with hσ
  set s : ℂ → ℂ := fun v => Complex.exp (c * (v - p)) with hs
  set τ : ℂ → ℂ := fun v => (s v - Complex.I) / (s v + Complex.I) with hτ
  have h1z {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : (1:ℂ) - z ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h] at hz
    simp at hz
  have hMim {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 0 < (M z).im := by
    have hn : Complex.normSq z < 1 := by
      rw [← Complex.sq_norm]
      have : ‖z‖ < 1 := by simpa using hz
      exact pow_lt_one₀ (norm_nonneg _) this two_ne_zero
    have h0 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (h1z hz)
    simp only [hM, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ h0
    rw [Complex.normSq_apply] at hn
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      zero_add, Complex.sub_im, zero_sub]
    nlinarith
  have hσd {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : DifferentiableAt ℂ σ z := by
    have h1 : DifferentiableAt ℂ M z :=
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) (h1z hz)).const_mul _
    exact ((h1.clog (Complex.mem_slitPlane_iff.2 (Or.inr (hMim hz).ne'))).const_mul k).const_add _
  have hσmem {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : σ z ∈ U := by
    have h1 := hMim hz
    have h2 : 0 < (M z).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => ?_
      exact h1.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    have h3 : (M z).arg < π := Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')
    have h4 : (σ z).re = p + (q - p) / π * (M z).arg := by
      simp only [hσ, hk_eq, Complex.add_re, Complex.ofReal_re, neg_mul, Complex.neg_re,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_sub, neg_neg, Complex.log_im]
    have h5 : 0 < (q - p) / π := div_pos hqp Real.pi_pos
    have h6 : (q - p) / π * π = q - p := div_mul_cancel₀ _ Real.pi_ne_zero
    have h7 := mul_lt_mul_of_pos_left h3 h5
    have h8 := mul_pos h5 h2
    show (σ z).re ∈ Ioo p q
    rw [h4]
    exact ⟨by linarith, by linarith⟩
  have hsim {v : ℂ} (hv : v ∈ U) : 0 < (s v).im := by
    have hv' : v.re ∈ Ioo p q := hv
    have h1 : (c * (v - p)).im = π / (q - p) * (v.re - p) := by
      rw [hc_eq, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.sub_re,
        Complex.ofReal_re]
    have h2 : 0 < π / (q - p) := div_pos Real.pi_pos hqp
    have h3 : π / (q - p) * (q - p) = π := div_mul_cancel₀ _ hqp.ne'
    have h4 := mul_lt_mul_of_pos_left (show v.re - p < q - p by linarith [hv'.2]) h2
    simp only [hs, Complex.exp_im]
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · rw [h1]; exact mul_pos h2 (by linarith [hv'.1])
    · rw [h1]; linarith
  have hsI {v : ℂ} (hv : v ∈ U) : s v + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith [hsim hv]
  have hτmem {v : ℂ} (hv : v ∈ U) : τ v ∈ ball (0:ℂ) 1 := by
    have h0 := hsim hv
    rw [mem_ball_zero_iff]
    simp only [hτ]
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hsI hv))]
    have h1 : ‖s v - Complex.I‖ ^ 2 < ‖s v + Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im,
        Complex.add_re, add_zero, Complex.add_im]
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hστ {v : ℂ} (hv : v ∈ U) : σ (τ v) = v := by
    have hv' : v.re ∈ Ioo p q := hv
    have h0 := hsI hv
    have h1 : M (τ v) = s v := by
      have h2 : (1:ℂ) - τ v ≠ 0 := h1z (hτmem hv)
      have h3 : 1 + τ v = 2 * s v / (s v + Complex.I) := by
        simp only [hτ]; field_simp; ring
      have h4 : 1 - τ v = 2 * Complex.I / (s v + Complex.I) := by
        simp only [hτ]; field_simp; ring
      simp only [hM, h3, h4]
      have := Complex.I_ne_zero
      field_simp
    have h5 : (c * (v - p)).im = π / (q - p) * (v.re - p) := by
      rw [hc_eq, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.sub_re,
        Complex.ofReal_re]
    have h6 : 0 < π / (q - p) := div_pos Real.pi_pos hqp
    have h7 : π / (q - p) * (q - p) = π := div_mul_cancel₀ _ hqp.ne'
    have h8 := mul_lt_mul_of_pos_left (show v.re - p < q - p by linarith [hv'.2]) h6
    have h9 : 0 < π / (q - p) * (v.re - p) := mul_pos h6 (by linarith [hv'.1])
    have h10 : Complex.log (s v) = c * (v - p) := by
      simp only [hs]
      refine Complex.log_exp ?_ ?_
      · rw [h5]; linarith [Real.pi_pos]
      · rw [h5]; linarith
    simp only [hσ, h1, h10]
    rw [← mul_assoc, hkc, one_mul]
    ring
  have hτd {v : ℂ} (hv : v ∈ U) : DifferentiableAt ℂ τ v := by
    have h1 : DifferentiableAt ℂ s v :=
      ((differentiableAt_id.sub_const _).const_mul c).cexp
    exact (h1.sub_const _).div (h1.add_const _) (hsI hv)
  have hgσ : DifferentiableOn ℂ (fun z => g (σ z) * deriv σ z) (ball 0 1) := by
    have h1 : DifferentiableOn ℂ σ (ball 0 1) := fun z hz => (hσd hz).differentiableWithinAt
    refine DifferentiableOn.mul ?_ (h1.deriv isOpen_ball)
    exact hg.comp h1 fun z hz => hσmem hz
  obtain ⟨Φ0, hΦ0⟩ := hgσ.isExactOn_ball
  refine ⟨fun v => Φ0 (τ v), fun v hv => ?_⟩
  have h1 := hΦ0 (τ v) (hτmem hv)
  have h2 := (hτd hv).hasDerivAt
  have h3 := h1.comp v h2
  have h4 := ((hσd (hτmem hv)).hasDerivAt).comp v h2
  have h5 : HasDerivAt (σ ∘ τ) 1 v := by
    refine (hasDerivAt_id v).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hv] with u hu
    exact hστ hu
  have h6 := h4.unique h5
  beta_reduce at h3
  rw [hστ hv] at h3
  rw [mul_assoc, h6, mul_one] at h3
  exact h3

/-- A holomorphic function on a strip whose derivative shifts by `I κ` under the period has
an affine mean over the periods of the vertical lines. -/
theorem mean_of_holo {p q : ℝ} (hpq : p < q) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Ioo p q}) {κ : ℝ}
    (hper : ∀ z ∈ {z : ℂ | z.re ∈ Ioo p q},
      F (z + (2 * π : ℝ) * Complex.I) = F z + Complex.I * κ) :
    ∃ α : ℝ, ∀ x ∈ Ioo p q,
      ∫ y in (0:ℝ)..2 * π, (F (x + y * Complex.I)).re = α + κ * x := by
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo p q} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : Convex ℝ U := (convex_Ioo p q).linear_preimage Complex.reLm
  obtain ⟨X, hX⟩ := strip_primitive hpq hF
  have hsh {z : ℂ} (hz : z ∈ U) : z + (2 * π : ℝ) * Complex.I ∈ U := by
    have : (z + (2 * π : ℝ) * Complex.I).re = z.re := by simp
    show (z + (2 * π : ℝ) * Complex.I).re ∈ Ioo p q
    rw [this]; exact hz
  set D : ℂ → ℂ := fun z => X (z + (2 * π : ℝ) * Complex.I) - X z - Complex.I * κ * z with hD
  have hDd {z : ℂ} (hz : z ∈ U) : HasDerivAt D 0 z := by
    have h1 := (hX _ (hsh hz)).comp_add_const z ((2 * π : ℝ) * Complex.I)
    have h2 := (h1.sub (hX z hz)).sub ((hasDerivAt_id z).const_mul (Complex.I * κ))
    refine h2.congr_deriv ?_
    rw [hper z hz]; ring
  set z0 : ℂ := (((p + q) / 2 : ℝ) : ℂ) with hz0
  have hz0U : z0 ∈ U := by
    show z0.re ∈ Ioo p q
    rw [hz0, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  have hDc {z : ℂ} (hz : z ∈ U) : D z = D z0 := by
    refine hUo.is_const_of_deriv_eq_zero hUc.isPreconnected
      (fun w hw => (hDd hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hDd hw).deriv) hz hz0U
  refine ⟨(-Complex.I * D z0).re, fun x hx => ?_⟩
  have hmem (y : ℝ) : (x:ℂ) + y * Complex.I ∈ U := by
    show ((x:ℂ) + y * Complex.I).re ∈ Ioo p q
    have : ((x:ℂ) + y * Complex.I).re = x := by simp
    rw [this]; exact hx
  have hline : Continuous fun y : ℝ => (x:ℂ) + y * Complex.I := by fun_prop
  have hFc : Continuous fun y : ℝ => F (x + y * Complex.I) :=
    hF.continuousOn.comp_continuous hline hmem
  have hderiv (y : ℝ) : HasDerivAt (fun y : ℝ => -Complex.I * X (x + y * Complex.I))
      (F (x + y * Complex.I)) y := by
    have h1 : HasDerivAt (fun y : ℝ => (x:ℂ) + y * Complex.I) Complex.I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)
    have h2 := ((hX _ (hmem y)).comp y h1).const_mul (-Complex.I)
    refine h2.congr_deriv ?_
    linear_combination -(F (x + y * Complex.I)) * Complex.I_sq
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun y _ => hderiv y) (hFc.intervalIntegrable _ _)
  have h4 : ∫ y in (0:ℝ)..2 * π, F (x + y * Complex.I) = (κ:ℂ) * x + -Complex.I * D z0 := by
    rw [h3, ← hDc (show (x:ℂ) ∈ U by simpa [hU] using hx)]
    simp only [hD, Complex.ofReal_zero, zero_mul, add_zero]
    linear_combination -(κ:ℂ) * x * Complex.I_sq
  have h5 := Complex.reCLM.intervalIntegral_comp_comm
    (hFc.intervalIntegrable (μ := volume) 0 (2 * π))
  simp only [Complex.reCLM_apply] at h5
  rw [h5, h4, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, add_comm]

/-- Cauchy-Riemann: a holomorphic function with constant real part on an open convex set is
constant. -/
theorem const_of_re_const {S : Set ℂ} (hS : IsOpen S) (hc : Convex ℝ S) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F S) {r : ℝ} (hr : ∀ z ∈ S, (F z).re = r) :
    ∀ z ∈ S, ∀ w ∈ S, F z = F w := by
  have h0 : ∀ z ∈ S, deriv F z = 0 := by
    intro z hz
    have hd := (hF.differentiableAt (hS.mem_nhds hz)).hasDerivAt
    have h1 : ∀ e : ℂ, (deriv F z * e).re = 0 := by
      intro e
      have h2 : HasDerivAt (fun t : ℝ => z + t * e) e 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const e).const_add z
      have h3 : HasDerivAt (fun t : ℝ => F (z + t * e)) (deriv F z * e) 0 := by
        have h4 : HasDerivAt F (deriv F z) (z + ((0:ℝ):ℂ) * e) := by simpa using hd
        exact h4.comp (0:ℝ) h2
      have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h3
      have h6 : HasDerivAt (fun t : ℝ => (F (z + t * e)).re) 0 0 := by
        refine (hasDerivAt_const (0:ℝ) r).congr_of_eventuallyEq ?_
        have h7 : Continuous fun t : ℝ => z + t * e := by fun_prop
        have h8 : (fun t : ℝ => z + t * e) ⁻¹' S ∈ 𝓝 (0:ℝ) :=
          h7.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hz)
        filter_upwards [h8] with t ht
        exact hr _ ht
      exact h5.unique h6
    have h9 := h1 1
    have h10 := h1 Complex.I
    rw [mul_one] at h9
    rw [Complex.mul_I_re] at h10
    exact Complex.ext h9 (by simpa using neg_eq_zero.1 h10)
  intro z hz w hw
  exact hS.is_const_of_deriv_eq_zero hc.isPreconnected hF h0 hz hw

/-- A harmonic function of period `2 π I` on a strip is the real part of a holomorphic
function which shifts by `I κ`. -/
theorem holo_of_harmonic {p q : ℝ} (hpq : p < q) {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v {z : ℂ | z.re ∈ Ioo p q})
    (hper : ∀ z ∈ {z : ℂ | z.re ∈ Ioo p q}, v (z + (2 * π : ℝ) * Complex.I) = v z) :
    ∃ (F : ℂ → ℂ) (κ : ℝ), DifferentiableOn ℂ F {z : ℂ | z.re ∈ Ioo p q} ∧
      (∀ z ∈ {z : ℂ | z.re ∈ Ioo p q}, v z = (F z).re) ∧
      ∀ z ∈ {z : ℂ | z.re ∈ Ioo p q}, F (z + (2 * π : ℝ) * Complex.I) = F z + Complex.I * κ := by
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo p q} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : Convex ℝ U := (convex_Ioo p q).linear_preimage Complex.reLm
  set g : ℂ → ℂ := fun z => fderiv ℝ v z 1 - Complex.I * fderiv ℝ v z Complex.I with hg
  have hgd : DifferentiableOn ℂ g U := fun z hz =>
    (HarmonicAt.analyticAt_complex_partial
      (hv z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := strip_primitive hpq hgd
  have hsh {z : ℂ} (hz : z ∈ U) : z + (2 * π : ℝ) * Complex.I ∈ U := by
    have : (z + (2 * π : ℝ) * Complex.I).re = z.re := by simp
    show (z + (2 * π : ℝ) * Complex.I).re ∈ Ioo p q
    rw [this]; exact hz
  set z0 : ℂ := (((p + q) / 2 : ℝ) : ℂ) with hz0
  have hz0U : z0 ∈ U := by
    show z0.re ∈ Ioo p q
    rw [hz0, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  have hvd {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ v z :=
    (hv z hz).1.differentiableAt (by norm_num)
  have hre {z : ℂ} (hz : z ∈ U) :
      HasFDerivAt (fun w => v w - (Φ w).re) (0 : ℂ →L[ℝ] ℝ) z := by
    have h1 : HasFDerivAt Φ ((ContinuousLinearMap.toSpanSingleton ℂ (g z)).restrictScalars ℝ) z :=
      (hΦ z hz).hasFDerivAt.restrictScalars ℝ
    have h2 := Complex.reCLM.hasFDerivAt.comp z h1
    have h3 := (hvd hz).hasFDerivAt.sub h2
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun e => ?_
    have h4 : e = (e.re : ℝ) • (1:ℂ) + (e.im : ℝ) • Complex.I := by
      simp [Complex.real_smul]
    have h5 : fderiv ℝ v z e = e.re * fderiv ℝ v z 1 + e.im * fderiv ℝ v z Complex.I := by
      conv_lhs => rw [h4]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h6 : (e * g z).re = e.re * fderiv ℝ v z 1 + e.im * fderiv ℝ v z Complex.I := by
      simp [hg, Complex.mul_re]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Complex.reCLM_apply, ContinuousLinearMap.zero_apply]
    rw [h5, h6, sub_self]
  set c : ℝ := v z0 - (Φ z0).re with hc
  have hconst {z : ℂ} (hz : z ∈ U) : v z - (Φ z).re = c := by
    refine hUo.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hUc.isPreconnected
      (fun w hw => (hre hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hre hw).fderiv) hz hz0U
  set Fn : ℂ → ℂ := fun z => Φ z + c with hFn
  have hFd : DifferentiableOn ℂ Fn U := fun z hz =>
    ((hΦ z hz).differentiableAt.add_const _).differentiableWithinAt
  have hvF : ∀ z ∈ U, v z = (Fn z).re := by
    intro z hz
    have := hconst hz
    simp only [hFn, Complex.add_re, Complex.ofReal_re]
    linarith
  have hgper {z : ℂ} (hz : z ∈ U) : g (z + (2 * π : ℝ) * Complex.I) = g z := by
    have h1 : (fun w => v (w + (2 * π : ℝ) * Complex.I)) =ᶠ[𝓝 z] v := by
      filter_upwards [hUo.mem_nhds hz] with w hw
      exact hper w hw
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at h2
    simp only [hg, h2]
  set D : ℂ → ℂ := fun z => Φ (z + (2 * π : ℝ) * Complex.I) - Φ z with hD
  have hDd {z : ℂ} (hz : z ∈ U) : HasDerivAt D 0 z := by
    have h1 := (hΦ _ (hsh hz)).comp_add_const z ((2 * π : ℝ) * Complex.I)
    have h2 := h1.sub (hΦ z hz)
    refine h2.congr_deriv ?_
    rw [hgper hz, sub_self]
  have hDc {z : ℂ} (hz : z ∈ U) : D z = D z0 := by
    refine hUo.is_const_of_deriv_eq_zero hUc.isPreconnected
      (fun w hw => (hDd hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hDd hw).deriv) hz hz0U
  have hDre : (D z0).re = 0 := by
    have h1 := hconst hz0U
    have h2 := hconst (hsh hz0U)
    rw [hper z0 hz0U] at h2
    simp only [hD, Complex.sub_re]
    linarith
  have hDI : D z0 = Complex.I * ((D z0).im : ℂ) := by
    apply Complex.ext
    · simp [hDre]
    · simp
  refine ⟨Fn, (D z0).im, hFd, hvF, fun z hz => ?_⟩
  have h1 := hDc hz
  simp only [hD] at h1 hDI ⊢
  simp only [hFn]
  linear_combination h1 + hDI

end MeanTools3

end IGBlueprint.Root802
