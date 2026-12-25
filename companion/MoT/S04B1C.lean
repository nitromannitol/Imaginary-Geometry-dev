import MoT.S04B1A
import MoT.S04B1B
import MoT.SrfRad

/-!
# B1, part C: the exponential martingale and its time change

`X = x₀ + √v B + d t`, `E = e^{aX}`, `φ = H ∘ e^{a·}` with `H` smooth of compact support. `martH` is the martingale part of `φ(X)`, `brkH` its
bracket. `exp(ν martH - ν² brkH/2)` is a martingale for every `ν` (`martingale_exp_martH`). With an independent Brownian motion `w` the
process `martH_t + w_{ct}` has the clock `brkH_t + c t`, and read in this clock it is a Brownian motion (`isPreBrownianReal_timeChange`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S04B1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `e^{aX_t}`. -/
def expP (v d x₀ a : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := Real.exp (a * (x₀ + Real.sqrt v * B t ω + d * t))

/-- The martingale part of `H(e^{aX})`. -/
def martH (v d x₀ a : ℝ) (H : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  H (expP v d x₀ a B t ω) - H (Real.exp (a * x₀)) - ∫ r in (0 : ℝ)..t, genH v d a H (expP v d x₀ a B r.toNNReal ω)

/-- Its bracket. -/
def brkH (v d x₀ a : ℝ) (H : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..t, brH v a H (expP v d x₀ a B r.toNNReal ω)

/-- `∫₀ᵗ k K = 1 - K_t` and `∫₀ᵗ (G - A) k K = A_t K_t` for `K = exp(-∫k)`, `A = ∫ k G`. -/
theorem feynmanKac_path {k G : ℝ → ℝ} (hk : Continuous k) (hG : Continuous G) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, k r * Real.exp (-∫ s in (0 : ℝ)..r, k s)) = 1 - Real.exp (-∫ s in (0 : ℝ)..t, k s) ∧
    (∫ r in (0 : ℝ)..t, (G r - ∫ s in (0 : ℝ)..r, k s * G s) * (k r * Real.exp (-∫ s in (0 : ℝ)..r, k s))) =
      (∫ s in (0 : ℝ)..t, k s * G s) * Real.exp (-∫ s in (0 : ℝ)..t, k s) := by
  have hI : ∀ r, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, k s) (k r) r := fun r => hk.integral_hasStrictDerivAt 0 r |>.hasDerivAt
  have hA : ∀ r, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, k s * G s) (k r * G r) r := fun r =>
    (hk.mul hG).integral_hasStrictDerivAt 0 r |>.hasDerivAt
  have hK : ∀ r, HasDerivAt (fun r => Real.exp (-∫ s in (0 : ℝ)..r, k s)) (Real.exp (-∫ s in (0 : ℝ)..r, k s) * -k r) r :=
    fun r => (hI r).neg.exp
  have hIc : Continuous fun r => ∫ s in (0 : ℝ)..r, k s := continuous_iff_continuousAt.2 fun r => (hI r).continuousAt
  have hAc : Continuous fun r => ∫ s in (0 : ℝ)..r, k s * G s := continuous_iff_continuousAt.2 fun r => (hA r).continuousAt
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -Real.exp (-∫ s in (0 : ℝ)..r, k s))
      (fun r _ => (hK r).neg.congr_deriv (by ring)) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp; ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => (∫ s in (0 : ℝ)..r, k s * G s) * Real.exp (-∫ s in (0 : ℝ)..r, k s))
      (fun r _ => ((hA r).mul (hK r)).congr_deriv (by ring)) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp

section

variable {B : ℝ≥0 → Ω → ℝ} {v d x₀ a : ℝ} {H : ℝ → ℝ}

theorem continuous_expP (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Continuous (expP v d x₀ a B · ω) := by
  have := hBc ω
  unfold expP; fun_prop

theorem measurable_expP {m : MeasurableSpace Ω} {t : ℝ≥0} (h : Measurable (B t)) : Measurable (expP v d x₀ a B t) := by
  unfold expP
  exact (((h.const_mul _).const_add _).add_const _ |>.const_mul _).exp

theorem martingale_exp_martH (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    (hv : 0 ≤ v) (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) (hs : HasCompactSupport H) (ν : ℝ) :
    Martingale (fun t ω => Real.exp (ν * martH v d x₀ a H B t ω - ν ^ 2 * brkH v d x₀ a H B t ω / 2)) (Bessel.natFilt hBm) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set 𝓕 := Bessel.natFilt hBm
  set E := expP v d x₀ a B with hE
  have hEc : ∀ ω, Continuous (E · ω) := continuous_expP hBc
  have hEa : ∀ t, Measurable[𝓕 t] (E t) := fun t => measurable_expP (Bessel.natFilt_adapted hBm t)
  -- the function `f = e^{νH}` of `u`
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u => Real.exp (ν * H u) := (contDiff_const.mul hH).exp
  have hGs : HasCompactSupport (deriv fun u => Real.exp (ν * H u)) := by
    have e : deriv (fun u => Real.exp (ν * H u)) = fun u => Real.exp (ν * H u) * ν * deriv H u := funext fun u => by
      rw [(((hH.differentiable (by simp) u).hasDerivAt.const_mul ν).exp).deriv]; ring
    rw [e]; exact hs.deriv.mul_left
  obtain ⟨C3, hC3⟩ := derivs_comp_exp_bound a hG hGs
  set κ : ℝ≥0 → Ω → ℝ := fun t ω => rateH v d a ν H (E t ω)
  set g : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (ν * H (E t ω))
  have hratec : Continuous (rateH v d a ν H) :=
    (continuous_const.mul (continuous_genH v d a hH)).add ((continuous_const.mul (continuous_brH v a hH)).div_const 2)
  have hκc : ∀ ω, Continuous (κ · ω) := fun ω => hratec.comp (hEc ω)
  have hgc : ∀ ω, Continuous (g · ω) := fun ω => (continuous_const.mul (hH.continuous.comp (hEc ω))).rexp
  have hκa : ∀ t, Measurable[𝓕 t] (κ t) := fun t => hratec.measurable.comp (hEa t)
  have hga : ∀ t, Measurable[𝓕 t] (g t) := fun t => (hG.continuous.measurable).comp (hEa t)
  -- Dynkin
  have hD := QuantumZipper.Dynkin.dynkin_additive hB hBc 𝓕 (Bessel.natFilt_adapted hBm) (Bessel.natFilt_le_past hBm)
    (b := fun _ : ℝ => d) (Lb := 0) (Mb := |d|) (LipschitzWith.const d) (fun _ => le_rfl) (u := x₀) (e := Real.sqrt v)
    (U := fun t ω => x₀ + Real.sqrt v * B t ω + d * t) (fun ω t => by simp; ring)
    (F := fun x => Real.exp (ν * H (Real.exp (a * x)))) (C := C3)
    ((contDiff_const.mul (hH.comp (contDiff_const.mul contDiff_id).exp)).exp.of_le (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))) hC3
  have hN : Martingale (fun t ω => g t ω - ∫ r in (0 : ℝ)..t, κ r.toNNReal ω * g r.toNNReal ω) 𝓕 P := by
    have h2 := hD.add (martingale_const 𝓕 P (Real.exp (ν * H (Real.exp (a * x₀)))))
    convert h2 using 1
    funext t ω
    simp only [Pi.add_apply, dynkinGen_exp hv d a ν hH]
    simp only [g, κ, hE, expP]
    ring
  -- bounds
  obtain ⟨CH, hCH⟩ := exists_bound hH.continuous hs
  obtain ⟨Cκ, hCκ⟩ := rateH_bound v d a ν hH hs
  have hCκ0 : 0 ≤ Cκ := (abs_nonneg _).trans (hCκ 0)
  set Cg := Real.exp (|ν| * CH) with hCg
  have hgb : ∀ t ω, |g t ω| ≤ Cg := fun t ω => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCH _) (abs_nonneg _)
  have hib : ∀ {f : ℝ → ℝ} {K : ℝ} (t : ℝ≥0), (∀ r, |f r| ≤ K) → |∫ r in (0 : ℝ)..t, f r| ≤ K * t := by
    intro f K t hf
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (f := f) (C := K) fun r _ => hf r
    simpa using this
  set K : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (-∫ r in (0 : ℝ)..t, κ r.toNNReal ω)
  have hrc : ∀ {f : ℝ≥0 → Ω → ℝ}, (∀ ω, Continuous (f · ω)) → ∀ ω, Continuous fun r : ℝ => f r.toNNReal ω := fun h ω =>
    (h ω).comp continuous_real_toNNReal
  have hcI : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun t : ℝ≥0 => ∫ r in (0 : ℝ)..t, f r := fun hf =>
    (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) 0).comp NNReal.continuous_coe
  have hKc : ∀ ω, Continuous (K · ω) := fun ω => (hcI (hrc hκc ω)).neg.rexp
  have hIm : ∀ {f : ℝ≥0 → Ω → ℝ}, (∀ t, Measurable[𝓕 t] (f t)) → (∀ ω, Continuous (f · ω)) → ∀ t : ℝ≥0,
      Measurable[𝓕 t] fun ω => ∫ r in (0 : ℝ)..t, f r.toNNReal ω := fun ha hc t => by
    have := measurable_integral_path (m := 𝓕 t) (t := t) (fun r hr => (ha r).mono (𝓕.mono hr) le_rfl) hc 0 zero_le
    simpa using this
  have hKa : ∀ t, Measurable[𝓕 t] (K t) := fun t => (hIm hκa hκc t).neg.exp
  have hQ := martingale_mul_integral hN (ρ := fun t ω => κ t ω * K t ω)
    (fun ω => (hgc ω).sub (hcI ((hrc hκc ω).mul (hrc hgc ω)))) (fun t => (hκa t).mul (hKa t)) (fun ω => (hκc ω).mul (hKc ω))
    (fun t => by
      refine ⟨max (Cg + Cκ * Cg * t) (Cκ * Real.exp (Cκ * t)), fun r hr ω => ⟨?_, ?_⟩⟩
      · refine le_trans ?_ (le_max_left _ _)
        refine (abs_sub _ _).trans (add_le_add (hgb r ω) ?_)
        refine (hib (f := fun r => κ r.toNNReal ω * g r.toNNReal ω) (K := Cκ * Cg) r fun s => ?_).trans
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hr) (by positivity))
        rw [abs_mul]; exact mul_le_mul (hCκ _) (hgb _ _) (abs_nonneg _) hCκ0
      · refine le_trans ?_ (le_max_right _ _)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (hCκ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hCκ0
        refine (neg_le_abs _).trans ((hib (f := fun r => κ r.toNNReal ω) (K := Cκ) r fun s => hCκ _).trans ?_)
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hr) hCκ0)
  have hfin := (hN.sub hQ).smul (Real.exp (-(ν * H (Real.exp (a * x₀)))))
  convert hfin using 1
  funext t ω
  have hp := feynmanKac_path (hrc hκc ω) (hrc hgc ω) t
  have hsum : (∫ r in (0 : ℝ)..t, κ r.toNNReal ω) = ν * (∫ r in (0 : ℝ)..t, genH v d a H (E r.toNNReal ω)) +
      ν ^ 2 / 2 * ∫ r in (0 : ℝ)..t, brH v a H (E r.toNNReal ω) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [κ, rateH]; ring
    · exact (continuous_const.mul ((continuous_genH v d a hH).comp (hrc hEc ω))).intervalIntegrable _ _
    · exact (continuous_const.mul ((continuous_brH v a hH).comp (hrc hEc ω))).intervalIntegrable _ _
  have hKt : ∀ r : ℝ, 0 ≤ r → K r.toNNReal ω = Real.exp (-∫ s in (0 : ℝ)..r, κ s.toNNReal ω) := fun r hr => by
    simp only [K, Real.coe_toNNReal r hr]
  have e1 : (∫ r in (0 : ℝ)..t, κ r.toNNReal ω * K r.toNNReal ω) = 1 - K t ω := by
    rw [← hp.1]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [hKt r hr.1]
  have e2 : (∫ r in (0 : ℝ)..t, (g r.toNNReal ω - ∫ s in (0 : ℝ)..(r.toNNReal : ℝ), κ s.toNNReal ω * g s.toNNReal ω) *
      (κ r.toNNReal ω * K r.toNNReal ω)) = (∫ s in (0 : ℝ)..t, κ s.toNNReal ω * g s.toNNReal ω) * K t ω := by
    rw [← hp.2]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [hKt r hr.1, Real.coe_toNNReal r hr.1]
  have e3 : Real.exp (ν * martH v d x₀ a H B t ω - ν ^ 2 * brkH v d x₀ a H B t ω / 2) =
      Real.exp (-(ν * H (Real.exp (a * x₀)))) * (g t ω * K t ω) := by
    simp only [g, K, ← Real.exp_add, hsum, martH, brkH]
    congr 1; ring
  rw [e3]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [e1, e2]
  ring

/-- `martH_t + w_{ct}`. -/
def noisy (v d x₀ a : ℝ) (H : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (t : ℝ≥0) (p : Ω × HalfPath) : ℝ :=
  martH v d x₀ a H B t p.1 + (p.2 (c * t) - p.2 0)

/-- The clock `brkH_t + c t`. -/
def noisyClock (v d x₀ a : ℝ) (H : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (p : Ω × HalfPath) (t : ℝ≥0) : ℝ :=
  brkH v d x₀ a H B t p.1 + c * t

theorem continuous_martH (hBc : ∀ ω, Continuous (B · ω)) (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) (ω : Ω) : Continuous (martH v d x₀ a H B · ω) := by
  have h1 := continuous_expP (v := v) (d := d) (x₀ := x₀) (a := a) hBc ω
  have h2 : Continuous fun r : ℝ => genH v d a H (expP v d x₀ a B r.toNNReal ω) :=
    (continuous_genH v d a hH).comp (h1.comp continuous_real_toNNReal)
  exact ((hH.continuous.comp h1).sub continuous_const).sub
    ((intervalIntegral.continuous_primitive (fun _ _ => h2.intervalIntegrable _ _) 0).comp NNReal.continuous_coe)

theorem continuous_brH_path (hBc : ∀ ω, Continuous (B · ω)) (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) (ω : Ω) :
    Continuous fun r : ℝ => brH v a H (expP v d x₀ a B r.toNNReal ω) :=
  (continuous_brH v a hH).comp ((continuous_expP hBc ω).comp continuous_real_toNNReal)

theorem brkH_mono (hBc : ∀ ω, Continuous (B · ω)) (hv : 0 ≤ v) (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) (ω : Ω) : Monotone (brkH v d x₀ a H B · ω) := by
  intro s t hst
  have hc := continuous_brH_path (v := v) (d := d) (x₀ := x₀) (a := a) hBc hH ω
  have := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t) (μ := volume)
  have h0 := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.2 hst)
    fun r (_ : r ∈ Icc (s : ℝ) t) => brH_nonneg hv a H (expP v d x₀ a B r.toNNReal ω)
  simp only [brkH]; linarith

theorem noisyClock_facts (hBc : ∀ ω, Continuous (B · ω)) (hv : 0 ≤ v) (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) {c : ℝ≥0} (hc : 0 < c) (p : Ω × HalfPath) :
    Continuous (noisyClock v d x₀ a H B c p) ∧ StrictMono (noisyClock v d x₀ a H B c p) ∧ noisyClock v d x₀ a H B c p 0 = 0 ∧
      ∀ r, (c : ℝ) * r ≤ noisyClock v d x₀ a H B c p r := by
  have hm := brkH_mono (d := d) (x₀ := x₀) (a := a) hBc hv hH p.1
  have h0 : brkH v d x₀ a H B 0 p.1 = 0 := by simp [brkH]
  refine ⟨?_, fun s t hst => ?_, by simp [noisyClock, h0], fun r => ?_⟩
  · exact ((intervalIntegral.continuous_primitive (fun _ _ => (continuous_brH_path hBc hH p.1).intervalIntegrable _ _) 0).comp
      NNReal.continuous_coe).add (continuous_const.mul NNReal.continuous_coe)
  · exact add_lt_add_of_le_of_lt (hm hst.le) (mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.2 hst) (NNReal.coe_pos.2 hc))
  · have := hm (zero_le (a := r)); simp only [h0] at this
    simp only [noisyClock]; linarith

theorem isPreBrownianReal_timeChange (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    (hB0 : ∀ ω, B 0 ω = 0) (hv : 0 ≤ v) (hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H) (hs : HasCompactSupport H) {c : ℝ≥0} (hc : 0 < c) :
    IsPreBrownianReal (fun u p => noisy v d x₀ a H B c (ZhanGT4.invClockT (noisyClock v d x₀ a H B c) u p) p) (P.prod wiener) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set 𝓕 := Bessel.natFilt hBm with h𝓕
  -- the noise as a Brownian motion
  set W : ℝ≥0 → HalfPath → ℝ := fun t w => (Real.sqrt c)⁻¹ * (w (c * t) - w 0) with hW
  have hWpre : IsPreBrownianReal W wiener := by
    have h1 := (isWiener_wiener.toIsPreBrownianReal).smul hc.ne'
    refine h1.congr fun t => ?_
    filter_upwards [isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    simp only [hW]; rw [hw, sub_zero]
  have hWm : ∀ t, Measurable (W t) := fun t =>
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
  have hWc : ∀ w, Continuous (W · w) := fun w => by simp only [hW]; fun_prop
  have hWf := ZhanGT4.A1RefCD.isFilteredBrownianReal_natural (P := wiener) ⟨hWpre, ae_of_all _ hWc⟩ hWm
  set 𝓦 := Filtration.natural W fun t => (hWm t).stronglyMeasurable
  have hWa : ∀ t, Measurable[𝓦 t] (W t) := hWf.2.1
  have hc0 : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
  have hnoise : ∀ t w, w (c * t) - w 0 = Real.sqrt c * W t w := fun t w => by simp only [hW]; field_simp
  have hEa : ∀ t, Measurable[𝓕 t] (expP v d x₀ a B t) := fun t => measurable_expP (Bessel.natFilt_adapted hBm t)
  have hEc := continuous_expP (v := v) (d := d) (x₀ := x₀) (a := a) hBc
  have hIm : ∀ {f : ℝ → ℝ}, Continuous f → ∀ t : ℝ≥0,
      Measurable[𝓕 t] fun ω => ∫ r in (0 : ℝ)..t, f (expP v d x₀ a B r.toNNReal ω) := fun {f} hf t => by
    have := measurable_integral_path (m := 𝓕 t) (t := t) (ρ := fun r ω => f (expP v d x₀ a B r ω))
      (fun r hr => hf.measurable.comp ((hEa r).mono (𝓕.mono hr) le_rfl)) (fun ω => hf.comp (hEc ω)) 0 zero_le
    simpa using this
  have hMa : ∀ t, Measurable[𝓕 t] (martH v d x₀ a H B t) := fun t =>
    ((hH.continuous.measurable.comp (hEa t)).sub_const _).sub (hIm (continuous_genH v d a hH) t)
  have hTa : ∀ t, Measurable[𝓕 t] (brkH v d x₀ a H B t) := fun t => hIm (continuous_brH v a hH) t
  have hf := noisyClock_facts (d := d) (x₀ := x₀) (a := a) hBc hv hH hc
  have key := ZhanGT4.isFilteredBrownianReal_timeChange (Q := P.prod wiener) (𝓕 := WholeField.prodFiltration 𝓕 𝓦)
    (Y := noisy v d x₀ a H B c) (C := noisyClock v d x₀ a H B c) (c := c)
    (fun p => (continuous_martH hBc hH p.1).add (by fun_prop))
    (fun t => by
      have h1 : Measurable[WholeField.prodFiltration 𝓕 𝓦 t] fun p : Ω × HalfPath => martH v d x₀ a H B t p.1 + Real.sqrt c * W t p.2 :=
        ((hMa t).comp (@measurable_fst Ω HalfPath (𝓕 t) (𝓦 t))).add
          (((hWa t).comp (@measurable_snd Ω HalfPath (𝓕 t) (𝓦 t))).const_mul _)
      have e : noisy v d x₀ a H B c t = fun p : Ω × HalfPath => martH v d x₀ a H B t p.1 + Real.sqrt c * W t p.2 :=
        funext fun p => by rw [noisy, hnoise]
      rw [e]; exact h1)
    (fun p => by simp [noisy, martH, expP, hB0]) (fun p => (hf p).1) (fun p => (hf p).2.1) (fun p => (hf p).2.2.1) hc0
    (fun p r => (hf p).2.2.2 r)
    (fun t => ((hTa t).comp (@measurable_fst Ω HalfPath (𝓕 t) (𝓦 t))).add_const _)
    (fun ν => by
      have h1 := martingale_prod_mul (martingale_exp_martH (d := d) (x₀ := x₀) (a := a) hB hBc hBm hv hH hs ν)
        (ZhanGT4.martingale_wald hWf (ν * Real.sqrt c))
      convert h1 using 1
      funext t p
      rw [ZhanGT4.wald, ← Real.exp_add]
      congr 1
      simp only [noisy, noisyClock, hnoise, mul_pow, Real.sq_sqrt hc0.le]
      ring)
  exact key.1.toIsPreBrownianReal

end

end MoT.S04B1
