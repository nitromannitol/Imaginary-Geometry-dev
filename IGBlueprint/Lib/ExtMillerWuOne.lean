import IGBlueprint.Lib.ExtMillerWuUp

/-!
# Miller–Wu, interior dimension: the first stage of the one-point lower bound

Until the ratio `X / Y` reaches `K`, a single supermartingale controls both the size of the point
and the time (`Gb.stage_one`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

section prob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ : ℝ}
  {z : ℂ} {N : ℝ≥0} {σ τ : Ω → ℝ≥0}

theorem contDiffOn_neg_rsTest (κ r C : ℝ) : ContDiffOn ℝ 3 (fun x => C - rsTest κ r x) rsDom :=
  contDiffOn_const.sub (contDiffOn_rsTest κ r)

/-- **Optional sampling from below** in a region where the one-point function is bounded. -/
theorem Gb.sample_lower (h : Gb P B) (hκ : 0 ≤ κ) (r : ℝ) (hz : 0 < z.im)
    (hσ : IsStoppingTime h.fl fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime h.fl fun ω => (τ ω : WithTop ℝ≥0)) (hστ : ∀ ω, σ ω ≤ τ ω)
    (hτN : ∀ ω, τ ω ≤ N) {C : ℝ}
    (hC : ∀ ω (t : ℝ≥0), σ ω ≤ t → t ≤ τ ω → rsTest κ r (rsProc κ B z t ω) ≤ C)
    {ζ : Ω → ℝ≥0∞} (hζ : Measurable[hσ.measurableSpace] ζ) (hζ1 : ∀ ω, ζ ω ≤ 1) :
    ∫⁻ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (σ ω) ω)) ∂P ≤
      ∫⁻ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (τ ω) ω)) ∂P := by
  have hPp : IsProbabilityMeasure P := h.bm.isGaussianProcess.isProbabilityMeasure
  have him : ∀ ω (t : ℝ≥0), z.im ≤ (rsProc κ B z t ω).1.im := fun ω t =>
    im_le_im_revMap _ (h.dc κ ω) z hz t.coe_nonneg
  have hnn : ∀ ω (t : ℝ≥0), 0 ≤ rsTest κ r (rsProc κ B z t ω) := fun ω t =>
    genTest_nonneg _ _ _ (hz.trans_le (him ω t))
  have hgen : ∀ x : ℂ × ℝ, z.im ≤ x.1.im →
      dynkinGen (rsDrift z.im) (rsNoise κ) (fun x => C - rsTest κ r x) x = 0 := fun x hx => by
    have hn := isOpen_rsDom.mem_nhds (hz.trans_le hx : x ∈ rsDom)
    have h1 := (contDiffOn_rsTest κ r).contDiffAt hn
    have e : (fun x => C - rsTest κ r x) = fun x => (fun _ : ℂ × ℝ => C) x + (-1) * rsTest κ r x := by
      funext x; ring
    rw [e, dynkinGen_add' contDiffAt_const (contDiffAt_const.mul h1), dynkinGen_const_mul' _ h1,
      dynkinGen_rsTest hκ r (hz.trans_le hx) hx]
    have : dynkinGen (rsDrift z.im) (rsNoise κ) (fun _ : ℂ × ℝ => C) x = 0 := by
      simp [dynkinGen, iteratedFDeriv_const_of_ne]
    rw [this]; ring
  have key := (h.dyn_one κ hz).super_mul (K := {x : ℂ × ℝ | z.im ≤ x.1.im}) (h.one_zero κ hz)
    isOpen_rsDom (isClosed_le continuous_const (Complex.continuous_im.comp continuous_fst))
    (fun x hx => hz.trans_le hx) (contDiffOn_neg_rsTest κ r C) (fun ω t _ => him ω t) hσ hτ hστ hτN
    (fun ω t h1 h2 => sub_nonneg.2 (hC ω t h1 h2))
    (fun ω t _ _ => (hgen _ (him ω t)).le)
    ((measurable_rsTest κ r).const_sub C) hζ
  have hζm : Measurable ζ := hζ.mono hσ.measurableSpace_le le_rfl
  have hm : ∀ {ρ : Ω → ℝ≥0}, IsStoppingTime h.fl (fun ω => (ρ ω : WithTop ℝ≥0)) →
      Measurable fun ω => rsTest κ r (rsProc κ B z (ρ ω) ω) := fun hρ =>
    (measurable_rsTest κ r).comp ((h.dyn_one κ hz).stop_meas' hρ)
  have hsum : ∀ {ρ : Ω → ℝ≥0}, IsStoppingTime h.fl (fun ω => (ρ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ ρ ω) → (∀ ω, ρ ω ≤ τ ω) →
      ∫⁻ ω, ζ ω * ENNReal.ofReal (C - rsTest κ r (rsProc κ B z (ρ ω) ω)) ∂P +
        ∫⁻ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (ρ ω) ω)) ∂P =
      ∫⁻ ω, ζ ω * ENNReal.ofReal C ∂P := fun {ρ} hρ h1 h2 => by
    have hm2 : Measurable fun ω => ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (ρ ω) ω)) :=
      hζm.mul (hm hρ).ennreal_ofReal
    rw [← lintegral_add_right _ hm2]
    refine lintegral_congr fun ω => ?_
    rw [← mul_add, ← ENNReal.ofReal_add (sub_nonneg.2 (hC ω _ (h1 ω) (h2 ω))) (hnn ω _)]
    congr 2; ring
  have e1 := hsum hσ (fun _ => le_rfl) hστ
  have e2 := hsum hτ hστ fun _ => le_rfl
  have hfin : ∫⁻ ω, ζ ω * ENNReal.ofReal (C - rsTest κ r (rsProc κ B z (σ ω) ω)) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ω, ENNReal.ofReal C ∂P) (by simp) (lintegral_mono fun ω => ?_)
    calc _ ≤ 1 * ENNReal.ofReal C :=
          mul_le_mul' (hζ1 ω) (ENNReal.ofReal_le_ofReal (by linarith [hnn ω (σ ω)]))
      _ = _ := one_mul _
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  calc _ = _ := e1
    _ = _ := e2.symm
    _ ≤ _ := by gcongr

end prob

/-- The clock is fast while the ratio is large and the size is controlled. -/
theorem clock_bound {W : ℝ → ℝ} (hW : Continuous W) {z : ℂ} (hz : z ∈ H) {K p μ Θ T : ℝ}
    (hK0 : 0 ≤ K) (hK : 3 ≤ K ^ 2) (hp : 0 < p) (hμ : 0 < μ) (hΘ : 0 < Θ) (hT : 0 ≤ T)
    (h1 : ∀ s ∈ Icc (0 : ℝ) T, K * (revMap W s z).im ≤ (revMap W s z).re)
    (h2 : ∀ s ∈ Icc (0 : ℝ) T, ‖revMap W s z‖ ^ (2 * p) * Real.exp (μ * ld W z s) ≤ Θ) :
    μ / p * Θ ^ (-(1 / p)) * T ≤ 1 := by
  have hd := fun r (hr : r ∈ Icc (0 : ℝ) T) =>
    (((hasDeriv_ld hW hz hT hr).const_mul (-(μ / p))).exp).fun_add
      ((hasDerivWithinAt_id r (Icc 0 T)).const_mul (μ / p * Θ ^ (-(1 / p))))
  have h0 := antitone_of_deriv hd (fun r hr => by
    have hr' : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hy := im_pos' hW hz hr'.1
    have hn : 0 < ‖revMap W r z‖ := hy.trans_le (Complex.im_le_norm _)
    have e := normSq_re_im (revMap W r z)
    have a1 := h1 r hr'
    have a2 := h2 r hr'
    have e2 : (2 / (revMap W r z) ^ 2).re = 2 * ((revMap W r z).re ^ 2 - (revMap W r z).im ^ 2) /
        (‖revMap W r z‖ ^ 2) ^ 2 := by rw [re_two_div_sq, e]
    rw [e2]
    set Y := (revMap W r z).im
    set X := (revMap W r z).re
    set n := ‖revMap W r z‖
    have b1 : 1 / n ^ 2 ≤ 2 * (X ^ 2 - Y ^ 2) / (n ^ 2) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (K * Y) ^ 2 ≤ X ^ 2 := by gcongr
      have : n ^ 2 ≤ 2 * (X ^ 2 - Y ^ 2) := by rw [e]; nlinarith [sq_nonneg Y]
      nlinarith [sq_nonneg n, mul_le_mul_of_nonneg_right this (sq_nonneg n)]
    -- the size against the clock
    have b2 : n ^ 2 ≤ Θ ^ (1 / p) * Real.exp (-(μ / p) * ld W z r) := by
      have h3 : n ^ (2 * p) ≤ Θ * Real.exp (-(μ * ld W z r)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact a2
      have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / p)
      rw [← Real.rpow_mul hn.le, Real.mul_rpow hΘ.le (Real.exp_pos _).le, ← Real.exp_mul] at h4
      have e3 : 2 * p * (1 / p) = ((2 : ℕ) : ℝ) := by push_cast; field_simp
      rw [e3, Real.rpow_natCast] at h4
      refine h4.trans (le_of_eq ?_)
      congr 2; field_simp
    have b3 : Θ ^ (-(1 / p)) ≤ Real.exp (-(μ / p) * ld W z r) * (1 / n ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity), Real.rpow_neg hΘ.le, inv_mul_le_iff₀ (by positivity)]
      exact b2
    have b4 : Real.exp (-(μ / p) * ld W z r) * (1 / n ^ 2) ≤ Real.exp (-(μ / p) * ld W z r) *
        (2 * (X ^ 2 - Y ^ 2) / (n ^ 2) ^ 2) := by gcongr
    have b5 := mul_le_mul_of_nonneg_left (b3.trans b4) (div_nonneg hμ.le hp.le)
    linarith) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have e0 : ld W z 0 = 0 := by simp [ld]
  simp only [id, e0, mul_zero, Real.exp_zero, add_zero] at h0
  have := Real.exp_pos (-(μ / p) * ld W z T)
  linarith

/-- The parameters of the first stage. -/
structure StA (κ r K p μ : ℝ) : Prop where
  hK0 : 0 ≤ K
  hK : 3 ≤ K ^ 2
  hp : 0 < p
  hμ : 0 < μ
  h1 : 2 * μ < p * (4 + κ - 4 * κ * r - 2 * κ * p)
  h2 : p * (4 + κ) ≤ K ^ 2 * (p * (4 + κ - 4 * κ * r - 2 * κ * p) - 2 * μ)

/-- The supermartingale of the first stage. -/
def stT (κ r p μ : ℝ) : ℂ × ℝ → ℝ := genTest (rsLam κ r + μ) (rsZeta κ r - 2 * r) (r + p)

theorem stT_val (κ r p μ : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    stT κ r p μ x = rsTest κ r x * (‖x.1‖ ^ (2 * p) * Real.exp (μ * x.2)) := by
  have hN : 0 < x.1.re ^ 2 + x.1.im ^ 2 := by positivity
  rw [stT, rsTest_eq_genTest, genTest, genTest, Real.rpow_add hN, ← sq_rpow (norm_nonneg _) p,
    normSq_re_im, add_mul, Real.exp_add]
  ring

theorem StA.gen {κ r K p μ : ℝ} (h : StA κ r K p μ) (hκ : 0 ≤ κ) {y₀ : ℝ} {x : ℂ × ℝ}
    (hx : 0 < x.1.im) (hy : y₀ ≤ x.1.im) (hr : K * x.1.im ≤ x.1.re) :
    dynkinGen (rsDrift y₀) (rsNoise κ) (stT κ r p μ) x ≤ 0 := by
  rw [stT, dynkinGen_genTest hκ _ _ _ hx hy]
  have h0 := genTest_nonneg (rsLam κ r + μ) (rsZeta κ r - 2 * r) (r + p) hx
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0 ?_) (by positivity)
  have e1 : 2 * (rsLam κ r + μ) + 2 * (rsZeta κ r - 2 * r) - 4 * (r + p) + (r + p) * κ +
      2 * κ * (r + p) * (r + p - 1) = 2 * μ - p * (4 + κ - 4 * κ * r - 2 * κ * p) := by
    simp only [rsLam, rsZeta]; ring
  have e2 : -2 * (rsLam κ r + μ) + 2 * (rsZeta κ r - 2 * r) + 4 * (r + p) + (r + p) * κ =
      p * (4 + κ) - 2 * μ := by
    simp only [rsLam, rsZeta]; ring
  rw [e1, e2]
  have h1 := h.h1
  have h2 := h.h2
  have h3 : (K * x.1.im) ^ 2 ≤ x.1.re ^ 2 := by
    have := mul_nonneg h.hK0 hx.le
    gcongr
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ p * (4 + κ - 4 * κ * r - 2 * κ * p) - 2 * μ)
  have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x.1.im)
  have h6 := mul_nonneg h.hμ.le (sq_nonneg x.1.im)
  nlinarith

end IGBlueprint.Lib.ExtMillerWu
