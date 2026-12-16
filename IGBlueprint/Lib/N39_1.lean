import IGBlueprint.Capacity
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-!
# Node 39.1, second conjunct: obstacle capacities in crossed annuli

IG.tex 17725-17732. Let `v` be a plateau competitor for `K` in `U` (smooth, compactly supported in
`U`, `= 1` near `K`). Every circle across an annulus `O_j` crossed by `K` contains a zero of `1 - v`,
so on that circle `∫ (1-v)² dθ ≤ 4π² ∫ |∂_θ (1-v)|² dθ` (`circle_bound`); in polar coordinates
(`polar_annulus`) this gives `∫_{O_j} (1-v)² ≤ 4π² (r b)² ∫_{O_j} |∇v|²` (`annulus_poincare`).
Multiplying `1 - v` by a radial cutoff `χ(|z-x|/r)` equal to one near `closure A_j` gives a plateau
competitor for the obstacle `U^c ∩ closure A_j` in `O_j` of energy `≤ C ∫_{O_j} |∇v|²` (`step`).
Summing over the disjoint `O_j` and optimizing over `v` gives `ring_bound`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function Metric
open scoped ENNReal NNReal ContDiff Real

namespace IGBlueprint.Lib.N39_1

open IGBlueprint

/-! ### Cauchy-Schwarz and the one-dimensional bound -/

theorem sq_lintegral_le {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ t, f t ∂μ) ^ 2 ≤ (∫⁻ t, f t ^ 2 ∂μ) * μ univ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e : ∀ y : ℝ≥0∞, y ^ (2 : ℝ) = y ^ 2 := fun y => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [e, Pi.mul_apply, mul_one, one_pow, lintegral_const, one_mul] at h
  calc (∫⁻ t, f t ∂μ) ^ 2
      ≤ ((∫⁻ t, f t ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ univ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = (∫⁻ t, f t ^ 2 ∂μ) * μ univ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- A function on `[-π, π]` vanishing at one point: `∫ g² ≤ 4π² ∫ g'²`. -/
theorem circle_bound {g dg : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (dg t) t) (hdg : Continuous dg)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-π) π) (h0 : g t₀ = 0) :
    ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (g t ^ 2) ≤
      ENNReal.ofReal (4 * π ^ 2) * ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (dg t ^ 2) := by
  have hvol : volume (Icc (-π) π) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Icc]; congr 1; ring
  have hIo : ∀ F : ℝ → ℝ≥0∞, ∫⁻ t in Ioo (-π) π, F t = ∫⁻ t in Icc (-π) π, F t :=
    fun F => setLIntegral_congr Ioo_ae_eq_Icc
  have hdi : IntegrableOn (fun s => |dg s|) (Icc (-π) π) := hdg.abs.integrableOn_Icc
  have hA : ENNReal.ofReal (∫ s in Icc (-π) π, |dg s|) ^ 2 ≤
      ENNReal.ofReal (2 * π) * ∫⁻ t in Icc (-π) π, ENNReal.ofReal (dg t ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall fun s => abs_nonneg _)]
    have h := sq_lintegral_le (μ := volume.restrict (Icc (-π) π))
      (f := fun s => ENNReal.ofReal |dg s|) hdg.abs.measurable.ennreal_ofReal.aemeasurable
    rw [Measure.restrict_apply_univ, hvol] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_comm]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hpt : ∀ t ∈ Icc (-π) π, ENNReal.ofReal (g t ^ 2) ≤
      ENNReal.ofReal (2 * π) * ∫⁻ t in Icc (-π) π, ENNReal.ofReal (dg t ^ 2) := by
    intro t ht
    have e : g t = ∫ s in t₀..t, dg s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
        (hdg.intervalIntegrable _ _), h0, sub_zero]
    have h1 : |g t| ≤ ∫ s in Icc (-π) π, |dg s| := by
      rw [e, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      simp only [Real.norm_eq_abs]
      exact setIntegral_mono_set hdi (Eventually.of_forall fun s => abs_nonneg _)
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ ht)).eventuallyLE
    calc ENNReal.ofReal (g t ^ 2) = ENNReal.ofReal |g t| ^ 2 := by
          rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ ENNReal.ofReal (∫ s in Icc (-π) π, |dg s|) ^ 2 := by gcongr
      _ ≤ _ := hA
  rw [hIo, hIo]
  calc ∫⁻ t in Icc (-π) π, ENNReal.ofReal (g t ^ 2)
      ≤ ∫⁻ t in Icc (-π) π, ENNReal.ofReal (2 * π) *
          ∫⁻ t in Icc (-π) π, ENNReal.ofReal (dg t ^ 2) := setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal (2 * π) * (∫⁻ t in Icc (-π) π, ENNReal.ofReal (dg t ^ 2)) *
          ENNReal.ofReal (2 * π) := by rw [setLIntegral_const, hvol]
    _ = ENNReal.ofReal (4 * π ^ 2) * ∫⁻ t in Icc (-π) π, ENNReal.ofReal (dg t ^ 2) := by
        rw [mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-! ### Polar coordinates on an annulus -/

theorem polar_annulus (x : ℂ) {ρ1 ρ2 : ℝ} (h1 : 0 ≤ ρ1) (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in {z : ℂ | ‖z - x‖ ∈ Ioo ρ1 ρ2}, F z =
      ∫⁻ ρ in Ioo ρ1 ρ2, ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal ρ * F (x + (ρ : ℂ) * Complex.exp (θ * Complex.I)) := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = {z : ℂ | ‖z - x‖ ∈ Ioo ρ1 ρ2} := ⟨_, rfl⟩
  rw [← hS]
  have hSm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_Ioo.preimage
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p =
      (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
    intro p
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * S.indicator F (x + Complex.polarCoord.symm p) := by
    have hc : Continuous fun p : ℝ × ℝ => x + Complex.polarCoord.symm p := by
      simp_rw [hsymm]; fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hF.indicator hSm).comp hc.measurable)
  have hin : ∀ ρ θ : ℝ, 0 < ρ →
      (x + Complex.polarCoord.symm (ρ, θ) ∈ S ↔ ρ ∈ Ioo ρ1 ρ2) := by
    intro ρ θ hρ
    rw [hS, mem_setOf_eq, add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos hρ]
  calc ∫⁻ z in S, F z = ∫⁻ z, S.indicator F z := (lintegral_indicator hSm F).symm
    _ = ∫⁻ w, S.indicator F (x + w) := (lintegral_add_left_eq_self _ x).symm
    _ = ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • S.indicator F (x + Complex.polarCoord.symm p) :=
        (Complex.lintegral_comp_polarCoord_symm (fun w => S.indicator F (x + w))).symm
    _ = ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ρ * S.indicator F (x + Complex.polarCoord.symm (ρ, θ)) := by
        rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
        simp only [smul_eq_mul]
        exact lintegral_prod _ hm.aemeasurable
    _ = ∫⁻ ρ in Ioi 0, (Ioo ρ1 ρ2).indicator (fun ρ => ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ρ * F (x + (ρ : ℂ) * Complex.exp (θ * Complex.I))) ρ := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
        by_cases h : ρ ∈ Ioo ρ1 ρ2
        · rw [indicator_of_mem h]
          refine lintegral_congr fun θ => ?_
          rw [indicator_of_mem ((hin ρ θ hρ).2 h), hsymm]
        · rw [indicator_of_notMem h]
          refine (lintegral_congr fun θ => ?_).trans lintegral_zero
          rw [indicator_of_notMem (fun hh => h ((hin ρ θ hρ).1 hh)), mul_zero]
    _ = _ := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 (show Ioo ρ1 ρ2 ⊆ Ioi 0 from fun ρ hρ => lt_of_le_of_lt h1 hρ.1)]

/-- **Poincaré on an annulus whose circles all meet the zero set.** -/
theorem annulus_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℂ) {ρ1 ρ2 : ℝ} (h1 : 0 ≤ ρ1)
    (hz : ∀ ρ ∈ Ioo ρ1 ρ2, ∃ z, ‖z - x‖ = ρ ∧ f z = 0) :
    ∫⁻ z in {z : ℂ | ‖z - x‖ ∈ Ioo ρ1 ρ2}, ENNReal.ofReal (f z ^ 2) ≤
      ENNReal.ofReal (4 * π ^ 2 * ρ2 ^ 2) *
        ∫⁻ z in {z : ℂ | ‖z - x‖ ∈ Ioo ρ1 ρ2}, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  have hfc : Continuous f := hf.continuous
  have hDc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  rw [polar_annulus x h1 (fun z => ENNReal.ofReal (f z ^ 2))
      (ENNReal.measurable_ofReal.comp (hfc.pow 2).measurable),
    polar_annulus x h1 (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hDc.norm.pow 2).measurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
  have hρ0 : 0 < ρ := lt_of_le_of_lt h1 hρ.1
  have hc : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => x + (ρ : ℂ) * Complex.exp (t * Complex.I))
      ((ρ : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I)) θ := by
    intro θ
    have h := ((hasDerivAt_id' (θ : ℂ)).mul_const Complex.I).cexp
    have h2 := (h.comp_ofReal.const_mul (ρ : ℂ)).const_add x
    simpa only [one_mul] using h2
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + (ρ : ℂ) * Complex.exp (t * Complex.I)))
      (fderiv ℝ f (x + (ρ : ℂ) * Complex.exp (t * Complex.I))
        ((ρ : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))) t := fun t =>
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hdgc : Continuous fun t : ℝ => fderiv ℝ f (x + (ρ : ℂ) * Complex.exp (t * Complex.I))
      ((ρ : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)) := by
    have hcc : Continuous fun t : ℝ => x + (ρ : ℂ) * Complex.exp (t * Complex.I) := by fun_prop
    exact (hDc.comp hcc).clm_apply (by fun_prop)
  have hdg : ∀ t : ℝ, (fderiv ℝ f (x + (ρ : ℂ) * Complex.exp (t * Complex.I))
      ((ρ : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))) ^ 2 ≤
        ρ ^ 2 * ‖fderiv ℝ f (x + (ρ : ℂ) * Complex.exp (t * Complex.I))‖ ^ 2 := by
    intro t
    have h := (fderiv ℝ f (x + (ρ : ℂ) * Complex.exp (t * Complex.I))).le_opNorm
      ((ρ : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ0, mul_one] at h
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at h2
    linarith
  obtain ⟨z, hzρ, hz0⟩ := hz ρ hρ
  have ht₀ : Complex.arg (z - x) ∈ Icc (-π) π :=
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hg0 : f (x + (ρ : ℂ) * Complex.exp (↑(Complex.arg (z - x)) * Complex.I)) = 0 := by
    rw [← hzρ, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    exact hz0
  have hcb := circle_bound hg hdgc ht₀ hg0
  set B := ∫⁻ t in Ioo (-π) π,
    ENNReal.ofReal (‖fderiv ℝ f (x + (ρ : ℂ) * Complex.exp (t * Complex.I))‖ ^ 2) with hBdef
  have hB : ∫⁻ t in Ioo (-π) π, ENNReal.ofReal ((fderiv ℝ f
      (x + (ρ : ℂ) * Complex.exp (t * Complex.I))
        ((ρ : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))) ^ 2) ≤
      ENNReal.ofReal (ρ ^ 2) * B := by
    rw [hBdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hdg t)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π,
        ENNReal.ofReal (f (x + (ρ : ℂ) * Complex.exp (t * Complex.I)) ^ 2)
      ≤ ENNReal.ofReal ρ * (ENNReal.ofReal (4 * π ^ 2) * (ENNReal.ofReal (ρ ^ 2) * B)) := by
        gcongr
        exact hcb.trans (by gcongr)
    _ = ENNReal.ofReal (4 * π ^ 2 * ρ ^ 2) * (ENNReal.ofReal ρ * B) := by
        rw [ENNReal.ofReal_mul (p := 4 * π ^ 2) (by positivity)]; ring
    _ ≤ ENNReal.ofReal (4 * π ^ 2 * ρ2 ^ 2) * (ENNReal.ofReal ρ * B) := by
        have hle : 4 * π ^ 2 * ρ ^ 2 ≤ 4 * π ^ 2 * ρ2 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρ.2.le 2) (by positivity)
        gcongr

/-! ### The radial cutoff -/

theorem exists_profile {a a' b' b : ℝ} (h1 : a < a') (h2 : a' < b') (h3 : b' < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∃ δ > 0, ∀ t ∈ Ioo (a' - δ) (b' + δ), χ t = 1) ∧
      (∃ a₁ b₁, a < a₁ ∧ b₁ < b ∧ ∀ t, χ t ≠ 0 → t ∈ Icc a₁ b₁) ∧
      ∃ L : ℝ≥0, LipschitzWith L χ := by
  set δ := min (a' - a) (b - b') / 3 with hδ
  have hm := lt_min (sub_pos.2 h1) (sub_pos.2 h3)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδa : 3 * δ ≤ a' - a := by rw [hδ]; linarith [min_le_left (a' - a) (b - b')]
  have hδb : 3 * δ ≤ b - b' := by rw [hδ]; linarith [min_le_right (a' - a) (b - b')]
  let f : ContDiffBump ((a' + b') / 2) :=
    ⟨(b' - a') / 2 + δ, (b' - a') / 2 + 2 * δ, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, fun t => ⟨f.nonneg, f.le_one⟩, ⟨δ, hδ0, fun t ht => ?_⟩,
    ⟨a' - 2 * δ, b' + 2 * δ, by linarith, by linarith, fun t ht => ?_⟩,
    ContDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport (f.contDiff (n := 1))
      one_ne_zero⟩
  · refine f.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq]
    change |t - (a' + b') / 2| ≤ (b' - a') / 2 + δ
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · have h : t ∈ Function.support f := ht
    rw [f.support_eq, mem_ball, Real.dist_eq] at h
    change |t - (a' + b') / 2| < (b' - a') / 2 + 2 * δ at h
    rw [abs_lt] at h
    constructor <;> linarith [h.1, h.2]

theorem norm_fderiv_radial_le {χ : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L χ) (x : ℂ) {r : ℝ}
    (hr : 0 < r) (z : ℂ) :
    ‖fderiv ℝ (fun w : ℂ => χ (‖w - x‖ / r)) z‖ ≤ L / r := by
  have hc : ((L * Real.toNNReal r⁻¹ : ℝ≥0) : ℝ) = L * r⁻¹ := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.2 hr).le]
  have hlip : LipschitzWith (L * Real.toNNReal r⁻¹) (fun w : ℂ => χ (‖w - x‖ / r)) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    calc dist (χ (‖w - x‖ / r)) (χ (‖w' - x‖ / r))
        ≤ L * dist (‖w - x‖ / r) (‖w' - x‖ / r) := hL.dist_le_mul _ _
      _ ≤ L * (r⁻¹ * dist w w') := by
          gcongr
          rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr, div_eq_inv_mul]
          gcongr
          calc |‖w - x‖ - ‖w' - x‖| ≤ ‖(w - x) - (w' - x)‖ := abs_norm_sub_norm_le _ _
            _ = dist w w' := by rw [sub_sub_sub_cancel_right, dist_eq_norm]
      _ = _ := by rw [hc]; ring
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hlip
  rw [hc] at h
  rwa [div_eq_mul_inv]

theorem energy_eq (D : Set ℂ) (f : ℂ → ℝ) :
    energy D f = (2 * π)⁻¹ * ∫ z in D, ‖fderiv ℝ f z‖ ^ 2 := rfl

theorem energy_nonneg (D : Set ℂ) (f : ℂ → ℝ) : 0 ≤ energy D f := by
  rw [energy_eq]
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun _ => sq_nonneg _)

/-! ### One annulus -/

theorem step {a a' b' b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hχ1 : ∀ t ∈ Ioo (a' - δ) (b' + δ), χ t = 1) {a₁ b₁ : ℝ} (ha₁ : a < a₁) (hb₁ : b₁ < b)
    (hχsupp : ∀ t, χ t ≠ 0 → t ∈ Icc a₁ b₁) {L : ℝ≥0} (hL : LipschitzWith L χ)
    {U : Window} {K : Set ℂ} {v : ℂ → ℝ} (hv : plateau K U v 1) (x : ℂ) {r : ℝ} (hr : 0 < r)
    (hcross : ∀ s ∈ Ioo (r * a) (r * b), ∃ z ∈ K, ‖z - x‖ = s) :
    capacity (win {z | ‖z - x‖ ∈ Ioo (r * a) (r * b)})
        ((points U)ᶜ ∩ closure (points (win {z | ‖z - x‖ ∈ Ioo (r * a') (r * b')}))) ≤
      (2 * π)⁻¹ * (2 + 8 * π ^ 2 * (L : ℝ) ^ 2 * b ^ 2) *
        ∫ z in {z | ‖z - x‖ ∈ Ioo (r * a) (r * b)}, ‖fderiv ℝ v z‖ ^ 2 := by
  have hnc : Continuous fun z : ℂ => ‖z - x‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = {z | ‖z - x‖ ∈ Ioo (r * a) (r * b)} := ⟨_, rfl⟩
  rw [← hS]
  have hSo : IsOpen S := by rw [hS]; exact isOpen_Ioo.preimage hnc
  have hSpts : points (win S) = S := hSo.interior_eq
  obtain ⟨hvs, hvc, hvU, V₀, -, hKV₀, hv1⟩ := hv
  have hvs' : ContDiff ℝ ∞ v := hvs
  obtain ⟨cj, hcj⟩ : ∃ f : ℂ → ℝ, f = fun z => χ (‖z - x‖ / r) := ⟨_, rfl⟩
  have hcj01 : ∀ z, 0 ≤ cj z ∧ cj z ≤ 1 := fun z => by rw [hcj]; exact hχ01 _
  have hcj0 : ∀ z, cj z ≠ 0 → ‖z - x‖ ∈ Icc (r * a₁) (r * b₁) := by
    intro z hz
    rw [hcj] at hz
    have h := hχsupp _ hz
    constructor
    · have := h.1; rw [le_div_iff₀ hr] at this; linarith
    · have := h.2; rw [div_le_iff₀ hr] at this; linarith
  have hra₁ : 0 < r * a₁ := mul_pos hr (ha.trans ha₁)
  have hcj_smooth : ContDiff ℝ ∞ cj := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z = x
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds z hra₁] with w hw
      by_contra hne
      have h1 := (hcj0 w hne).1
      rw [hz, mem_ball, dist_eq_norm] at hw
      linarith
    · rw [hcj]
      exact hχs.contDiffAt.comp z (((contDiffAt_norm ℝ (sub_ne_zero.2 hz)).comp z
        (contDiffAt_id.sub contDiffAt_const)).div_const r)
  have hcj_cs : HasCompactSupport cj :=
    HasCompactSupport.intro (isCompact_closedBall x (r * b₁)) fun z hz => by
      by_contra hne
      exact hz (mem_closedBall_iff_norm.2 (hcj0 z hne).2)
  have hT : tsupport cj ⊆ S := by
    have hTc : IsClosed {z : ℂ | ‖z - x‖ ∈ Icc (r * a₁) (r * b₁)} := isClosed_Icc.preimage hnc
    refine (closure_minimal (fun z hz => hcj0 z hz) hTc).trans fun z hz => ?_
    rw [hS]
    exact ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left ha₁ hr) hz.1,
      lt_of_le_of_lt hz.2 (mul_lt_mul_of_pos_left hb₁ hr)⟩
  have hDcj : ∀ z, ‖fderiv ℝ cj z‖ ≤ L / r := fun z => by
    rw [hcj]; exact norm_fderiv_radial_le hL x hr z
  have hws : ContDiff ℝ ∞ (fun z => (1 - v z) * cj z) :=
    (contDiff_const.sub hvs').mul hcj_smooth
  have hplat : plateau ((points U)ᶜ ∩
      closure (points (win {z | ‖z - x‖ ∈ Ioo (r * a') (r * b')}))) (win S)
      (fun z => (1 - v z) * cj z) 1 := by
    refine ⟨hws, hcj_cs.mul_left, ?_, ?_⟩
    · rw [hSpts]
      exact tsupport_mul_subset_right.trans hT
    · refine ⟨(tsupport v)ᶜ ∩ {z | ‖z - x‖ / r ∈ Ioo (a' - δ) (b' + δ)},
        (isClosed_tsupport v).isOpen_compl.inter (isOpen_Ioo.preimage (hnc.div_const r)), ?_, ?_⟩
      · rintro z ⟨hzU, hzA⟩
        refine ⟨fun hz => hzU (hvU hz), ?_⟩
        have hzA' : z ∈ closure {z : ℂ | ‖z - x‖ ∈ Ioo (r * a') (r * b')} :=
          closure_mono interior_subset hzA
        have h : z ∈ {z : ℂ | ‖z - x‖ ∈ Icc (r * a') (r * b')} :=
          closure_minimal (fun w (hw : ‖w - x‖ ∈ Ioo (r * a') (r * b')) =>
            (⟨hw.1.le, hw.2.le⟩ : ‖w - x‖ ∈ Icc (r * a') (r * b'))) (isClosed_Icc.preimage hnc) hzA'
        show ‖z - x‖ / r ∈ Ioo (a' - δ) (b' + δ)
        constructor
        · rw [lt_div_iff₀ hr]; nlinarith [h.1, mul_pos hδ0 hr]
        · rw [div_lt_iff₀ hr]; nlinarith [h.2, mul_pos hδ0 hr]
      · rintro z ⟨hz1, hz2⟩
        show (1 - v z) * cj z = 1
        rw [image_eq_zero_of_notMem_tsupport hz1, sub_zero, one_mul, hcj]
        exact hχ1 _ hz2
  have hcap : capacity (win S) ((points U)ᶜ ∩
      closure (points (win {z | ‖z - x‖ ∈ Ioo (r * a') (r * b')}))) ≤
      energy (points (win S)) (fun z => (1 - v z) * cj z) := by
    unfold capacity
    refine csInf_le ?_ ⟨_, hplat, rfl⟩
    refine ⟨0, ?_⟩
    rintro c ⟨g, -, rfl⟩
    exact energy_nonneg _ _
  refine hcap.trans ?_
  rw [energy_eq, hSpts, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
  -- integrability on the bounded annulus
  have hint : ∀ g : ℂ → ℝ, Continuous g → IntegrableOn g S := fun g hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x (r * b))).mono_set fun z hz => by
      rw [hS] at hz; exact mem_closedBall_iff_norm.2 hz.2.le
  have e1 : ∀ z, ‖fderiv ℝ (fun z => 1 - v z) z‖ = ‖fderiv ℝ v z‖ := fun z => by
    rw [fderiv_const_sub, norm_neg]
  -- Poincaré
  have hP : ∫ z in S, (1 - v z) ^ 2 ≤ 4 * π ^ 2 * (r * b) ^ 2 * ∫ z in S, ‖fderiv ℝ v z‖ ^ 2 := by
    have hz : ∀ ρ ∈ Ioo (r * a) (r * b), ∃ z, ‖z - x‖ = ρ ∧ (fun z => 1 - v z) z = 0 := by
      intro ρ hρ
      obtain ⟨z, hzK, hz⟩ := hcross ρ hρ
      have h1 : v z = 1 := hv1 (hKV₀ hzK)
      exact ⟨z, hz, by simp only [h1, sub_self]⟩
    have h := annulus_poincare (contDiff_const.sub hvs') x (by positivity : 0 ≤ r * a) hz
    simp only [e1] at h
    rw [← hS] at h
    have c1 : ENNReal.ofReal (∫ z in S, (1 - v z) ^ 2) =
        ∫⁻ z in S, ENNReal.ofReal ((1 - v z) ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal (hint _ ((continuous_const.sub hvs'.continuous).pow 2))
        (Eventually.of_forall fun z => sq_nonneg _)
    have c2 : ENNReal.ofReal (∫ z in S, ‖fderiv ℝ v z‖ ^ 2) =
        ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal
        (hint _ ((hvs'.continuous_fderiv (by simp)).norm.pow 2))
        (Eventually.of_forall fun z => sq_nonneg _)
    rw [← c1, ← c2, ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))).1 h
  -- pointwise bound on the gradient of the competitor
  have hF : ∀ z, ‖fderiv ℝ (fun z => (1 - v z) * cj z) z‖ ^ 2 ≤
      2 * ((L : ℝ) / r) ^ 2 * (1 - v z) ^ 2 + 2 * ‖fderiv ℝ v z‖ ^ 2 := by
    intro z
    have hd1 : HasFDerivAt (fun z => 1 - v z) (fderiv ℝ (fun z => 1 - v z) z) z :=
      ((contDiff_const.sub hvs').differentiable (by simp) z).hasFDerivAt
    have hd2 : HasFDerivAt cj (fderiv ℝ cj z) z :=
      (hcj_smooth.differentiable (by simp) z).hasFDerivAt
    have hd : HasFDerivAt (fun z => (1 - v z) * cj z)
        ((1 - v z) • fderiv ℝ cj z + cj z • fderiv ℝ (fun z => 1 - v z) z) z := hd1.mul hd2
    rw [hd.fderiv]
    have hb : ‖(1 - v z) • fderiv ℝ cj z + cj z • fderiv ℝ (fun z => 1 - v z) z‖ ≤
        |1 - v z| * ((L : ℝ) / r) + ‖fderiv ℝ v z‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hDcj z) (abs_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, e1, abs_of_nonneg (hcj01 z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcj01 z).2
    have h0 : 0 ≤ |1 - v z| * ((L : ℝ) / r) := by positivity
    calc ‖(1 - v z) • fderiv ℝ cj z + cj z • fderiv ℝ (fun z => 1 - v z) z‖ ^ 2
        ≤ (|1 - v z| * ((L : ℝ) / r) + ‖fderiv ℝ v z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ ≤ 2 * ((L : ℝ) / r) ^ 2 * (1 - v z) ^ 2 + 2 * ‖fderiv ℝ v z‖ ^ 2 := by
          have hsq : (|1 - v z| * ((L : ℝ) / r)) ^ 2 = ((L : ℝ) / r) ^ 2 * (1 - v z) ^ 2 := by
            rw [mul_pow, sq_abs, mul_comm]
          nlinarith [sq_nonneg (|1 - v z| * ((L : ℝ) / r) - ‖fderiv ℝ v z‖)]
  have i1 : IntegrableOn (fun z => ‖fderiv ℝ (fun z => (1 - v z) * cj z) z‖ ^ 2) S :=
    hint _ ((hws.continuous_fderiv (by simp)).norm.pow 2)
  have i2 : IntegrableOn (fun z => (1 - v z) ^ 2) S :=
    hint _ ((continuous_const.sub hvs'.continuous).pow 2)
  have i3 : IntegrableOn (fun z => ‖fderiv ℝ v z‖ ^ 2) S :=
    hint _ ((hvs'.continuous_fderiv (by simp)).norm.pow 2)
  have i2' : IntegrableOn (fun z => 2 * ((L : ℝ) / r) ^ 2 * (1 - v z) ^ 2) S := i2.const_mul _
  have i3' : IntegrableOn (fun z => 2 * ‖fderiv ℝ v z‖ ^ 2) S := i3.const_mul _
  have i4 : IntegrableOn (fun z => 2 * ((L : ℝ) / r) ^ 2 * (1 - v z) ^ 2 +
      2 * ‖fderiv ℝ v z‖ ^ 2) S := i2'.add i3'
  calc ∫ z in S, ‖fderiv ℝ (fun z => (1 - v z) * cj z) z‖ ^ 2
      ≤ ∫ z in S, (2 * ((L : ℝ) / r) ^ 2 * (1 - v z) ^ 2 + 2 * ‖fderiv ℝ v z‖ ^ 2) :=
        setIntegral_mono i1 i4 hF
    _ = 2 * ((L : ℝ) / r) ^ 2 * (∫ z in S, (1 - v z) ^ 2) +
          2 * (∫ z in S, ‖fderiv ℝ v z‖ ^ 2) := by
        rw [integral_add i2' i3']
        congr 1 <;> exact integral_const_mul _ _
    _ ≤ 2 * ((L : ℝ) / r) ^ 2 * (4 * π ^ 2 * (r * b) ^ 2 * ∫ z in S, ‖fderiv ℝ v z‖ ^ 2) +
          2 * (∫ z in S, ‖fderiv ℝ v z‖ ^ 2) := by gcongr
    _ = (2 + 8 * π ^ 2 * (L : ℝ) ^ 2 * b ^ 2) * ∫ z in S, ‖fderiv ℝ v z‖ ^ 2 := by
        field_simp
        ring

/-! ### Summing over disjoint annuli -/

/-- **Conjunct 2 of node 39.1** with the radii of `A ⋐ O` written out (`a < a' < b' < b`). -/
theorem ring_bound {a a' b' b : ℝ} (ha : 0 < a) (h1 : a < a') (h2 : a' < b') (h3 : b' < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Window) (x : ℂ) (K : Set ℂ), IsCompact K → K ⊆ points U →
      ∀ (n : ℕ) (r : Fin n → ℝ),
        (∀ j, 0 < r j ∧ ∀ s ∈ Ioo (r j * a) (r j * b), ∃ z ∈ K, ‖z - x‖ = s) →
        Pairwise (fun i j => Disjoint (points (win {z | ‖z - x‖ ∈ Ioo (r i * a) (r i * b)}))
          (points (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)}))) →
        ∑ j, capacity (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)})
            ((points U)ᶜ ∩ closure (points (win {z | ‖z - x‖ ∈ Ioo (r j * a') (r j * b')}))) ≤
          C * capacity U K := by
  obtain ⟨χ, hχs, hχ01, ⟨δ, hδ0, hχ1⟩, ⟨a₁, b₁, ha₁, hb₁, hχsupp⟩, L, hL⟩ :=
    exists_profile h1 h2 h3
  have hC : 0 < 2 + 8 * π ^ 2 * (L : ℝ) ^ 2 * b ^ 2 := by positivity
  refine ⟨_, hC, ?_⟩
  intro U x K hK hKU n r hr hdisj
  set C := 2 + 8 * π ^ 2 * (L : ℝ) ^ 2 * b ^ 2 with hCdef
  have hnc : Continuous fun z : ℂ => ‖z - x‖ :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hpts : ∀ j, points (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)}) =
      {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)} := fun j =>
    (isOpen_Ioo.preimage hnc).interior_eq
  have hne : {c | ∃ g, plateau K U g 1 ∧ c = energy (points U) g}.Nonempty := by
    obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
    obtain ⟨χ', -, hχ'1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := U)
      hK.cthickening hεU
    exact ⟨_, χ', ⟨χ'.contDiff, χ'.hasCompactSupport, χ'.tsupport_subset, thickening ε K,
      isOpen_thickening, self_subset_thickening hε K,
      fun z hz => hχ'1 (thickening_subset_cthickening ε K hz)⟩, rfl⟩
  have key : ∀ c ∈ {c | ∃ g, plateau K U g 1 ∧ c = energy (points U) g},
      (∑ j, capacity (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)})
        ((points U)ᶜ ∩ closure (points (win {z | ‖z - x‖ ∈ Ioo (r j * a') (r j * b')})))) / C
        ≤ c := by
    rintro c ⟨v, hv, rfl⟩
    rw [div_le_iff₀ hC]
    have hvU : tsupport v ⊆ points U := hv.2.2.1
    have hvs' : ContDiff ℝ ∞ v := hv.1
    have hFi : Integrable (fun z => ‖fderiv ℝ v z‖ ^ 2) :=
      ((hvs'.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hv.2.1 fun z hz => by
          show ‖fderiv ℝ v z‖ ^ 2 = 0
          rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero]; ring)
    have hsum : ∑ j, ∫ z in {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)}, ‖fderiv ℝ v z‖ ^ 2 ≤
        ∫ z, ‖fderiv ℝ v z‖ ^ 2 := by
      have hUn := integral_iUnion_fintype (μ := volume)
        (s := fun j => {z : ℂ | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)})
        (f := fun z => ‖fderiv ℝ v z‖ ^ 2)
        (fun j => (isOpen_Ioo.preimage hnc).measurableSet)
        (fun i j hij => by
          have h : Disjoint (points (win {z | ‖z - x‖ ∈ Ioo (r i * a) (r i * b)}))
              (points (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)})) := hdisj hij
          rw [hpts i, hpts j] at h
          exact h)
        (fun j => hFi.integrableOn)
      rw [← hUn]
      exact setIntegral_le_integral hFi (Eventually.of_forall fun z => sq_nonneg _)
    have hU : ∫ z, ‖fderiv ℝ v z‖ ^ 2 = ∫ z in points U, ‖fderiv ℝ v z‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hvU h)), norm_zero]
        ring).symm
    calc ∑ j, capacity (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)})
          ((points U)ᶜ ∩ closure (points (win {z | ‖z - x‖ ∈ Ioo (r j * a') (r j * b')})))
        ≤ ∑ j, (2 * π)⁻¹ * C *
            ∫ z in {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)}, ‖fderiv ℝ v z‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => step ha hχs hχ01 hδ0 hχ1 ha₁ hb₁ hχsupp hL hv x
            (hr j).1 (hr j).2
      _ = (2 * π)⁻¹ * C *
            ∑ j, ∫ z in {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)}, ‖fderiv ℝ v z‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (2 * π)⁻¹ * C * ∫ z, ‖fderiv ℝ v z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = energy (points U) v * C := by rw [energy_eq, hU]; ring
  have hle := le_csInf hne key
  calc ∑ j, capacity (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)})
        ((points U)ᶜ ∩ closure (points (win {z | ‖z - x‖ ∈ Ioo (r j * a') (r j * b')})))
      = C * ((∑ j, capacity (win {z | ‖z - x‖ ∈ Ioo (r j * a) (r j * b)})
        ((points U)ᶜ ∩ closure (points (win {z | ‖z - x‖ ∈ Ioo (r j * a') (r j * b')})))) / C) := by
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hC.ne']
    _ ≤ C * capacity U K := mul_le_mul_of_nonneg_left hle hC.le

end IGBlueprint.Lib.N39_1
