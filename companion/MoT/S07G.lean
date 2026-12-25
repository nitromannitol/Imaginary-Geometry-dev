import MoT.S07GD

/-!
# S07G: the reversed marked driver in the disk (, piece 7.7; text §7, equation (rdisk))

Readings, none weaker than the plan. Every `k > 0` is allowed. The filtration is the marked driver only
(`Anc7.drivenBy`, without the chart `Φ_t`) with the null sets added. The equations for `dU/U` and `dV/V` are given in integrated
form (exponentials), so no stochastic integral occurs in the statement.
Files: A functionals of the path, B law of the noise, C equation of the force angle, D filtration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped NNReal Real

namespace MoT.S07G

open S07F (startAt)

theorem cis_neg' (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]

theorem cis_w (a : PlaneRay) (s : ℝ) : cis (a.w s) = cis (-a.U s) := by
  rw [PlaneRay.w, cis_neg', cis_neg', Lib.N20_0.cis_fracTurn_view]

theorem cis_tip (a : PlaneRay) (t : ℝ) : cis (tipAngle a t) = Anc7.rayTip a t := (cis_w a (-t)).symm

theorem cis_two_pi : cis (2 * π) = 1 := by
  unfold cis; push_cast; exact Complex.exp_two_pi_mul_I

theorem cis_force (a : PlaneRay) (t : ℝ) : cis (forceAngle a t) = Anc7.rayForce a t := by
  rw [Anc7.rayForce, PlaneRay.v, sub_eq_add_neg, ← Lib.cis_mul_cis, cis_w, forceAngle, tipAngle, gapAngle, Lib.cis_mul_cis,
    show -a.U (-t) + (2 * π - a.X (-t)) = -a.U (-t) + -a.X (-t) + 2 * π by ring, ← Lib.cis_mul_cis, cis_two_pi, mul_one]

/-- `𝒫(e^{ix}) = i cot (x/2)` on `[0, 2π]`, with value `0` at both ends. -/
theorem radQ_cis {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) : radQ (cis x) = Complex.I * (Real.cot (x / 2) : ℝ) := by
  rcases eq_or_ne (Real.sin (x / 2)) 0 with h | h
  · have h1 : cis x = 1 := by
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · simp [← h0, cis]
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · rw [h2, cis_two_pi]
      · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    simp [radQ, h1, Real.cot_eq_cos_div_sin, h]
  · have hs : Complex.sin ((x / 2 : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast h
    have e : cis x = (Complex.cos ((x / 2 : ℝ) : ℂ) + Complex.sin ((x / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
      rw [← Complex.exp_mul_I, ← Complex.exp_nat_mul, cis]
      congr 1; push_cast; ring
    have hcs := Complex.sin_sq_add_cos_sq ((x / 2 : ℝ) : ℂ)
    have hq : ((Real.cot (x / 2) : ℝ) : ℂ) = Complex.cos ((x / 2 : ℝ) : ℂ) / Complex.sin ((x / 2 : ℝ) : ℂ) := by
      rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [radQ, e, hq]
    set c := Complex.cos ((x / 2 : ℝ) : ℂ)
    set s := Complex.sin ((x / 2 : ℝ) : ℂ)
    have hI := Complex.I_sq
    have hu : (c - s * Complex.I) * (c + s * Complex.I) = 1 := by linear_combination hcs - s ^ 2 * hI
    have hne : c + s * Complex.I ≠ 0 := right_ne_zero_of_mul_eq_one hu
    have e1 : 1 - (c + s * Complex.I) ^ 2 = -(2 * s * Complex.I) * (c + s * Complex.I) := by linear_combination -hu
    have e2 : 1 + (c + s * Complex.I) ^ 2 = 2 * c * (c + s * Complex.I) := by linear_combination -hu
    rw [e1, e2, mul_div_mul_right _ _ hne]
    rw [div_eq_iff (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hs) Complex.I_ne_zero))]
    rw [show Complex.I * (c / s) * -(2 * s * Complex.I) = -2 * Complex.I ^ 2 * c * (s / s) by ring, div_self hs, hI]
    ring

/-- The driver ratio is `𝒫(V/U) = i cot (𝔵/2)`. -/
theorem radQ_ratio {a : PlaneRay} (h : Good a) (t : ℝ) :
    radQ (Anc7.rayForce a t / Anc7.rayTip a t) = Complex.I * (Real.cot (gapAngle a t / 2) : ℝ) := by
  have hm := h.mem (-t)
  rw [← radQ_cis (x := gapAngle a t) ⟨by unfold gapAngle; linarith [hm.2], by unfold gapAngle; linarith [hm.1]⟩, ← cis_force,
    ← cis_tip, div_eq_mul_inv, ← cis_neg', Lib.cis_mul_cis, forceAngle, add_neg_cancel_comm]

theorem cot_gap (a : PlaneRay) (t : ℝ) : Real.cot (gapAngle a t / 2) = -Real.cot (revX a t / 2) := cot_reflect _

/-- The two real equations along a good ray. -/
theorem angles_eq {k w : ℝ} (hk : 0 < k) {a : PlaneRay} (h : Good a) (t₀ : ℝ) (s : ℝ≥0) :
    gapAngle a (t₀ + s) = gapAngle a t₀ - √k * rawB k w t₀ s a + w / 2 * ∫ u in t₀..t₀ + s, Real.cot (gapAngle a u / 2) ∧
    forceAngle a (t₀ + s) = forceAngle a t₀ - ∫ u in t₀..t₀ + s, Real.cot (gapAngle a u / 2) := by
  have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  simp only [cot_gap, intervalIntegral.integral_neg]
  constructor
  · rw [rawB, noise, cotI_startAt h.contR, mul_div_cancel₀ _ hs]
    simp only [startAt, NNReal.coe_zero, add_zero, gapAngle, revX]
    ring
  · have h1 := h.force (-(t₀ + s)) (-t₀)
    rw [← intervalIntegral.integral_comp_neg fun u => Real.cot (a.X u / 2)] at h1
    simp only [forceAngle, tipAngle, gapAngle, revX, PlaneRay.V] at h1 ⊢
    linarith

/-- **The reversed marked driver** (text §7, `eq:rdisk`). Let `a` be the marked ray of whole-plane
`SLE_k(w-2)`, read in the reverse time `t`. With `r = w + 2` and `γ = √k`, almost surely the angles
`𝔲` of the driving point `U`, `𝔳 = 𝔲 + 𝔵` of the force point `V`, and the gap `𝔵 ∈ [0, 2π]` are continuous, and
`cot (𝔵/2)` is integrable on bounded intervals. For each `t₀` there is a Brownian motion `B` for the
completed filtration `(𝒟_{t₀+s})_{s ≥ 0}` of the marked driver, with every path continuous from `0`, such that almost
surely, for all `s ≥ 0`, with integrals over `[t₀, t₀+s]`,
`𝔵 = 𝔵_{t₀} - γ B_s + (w/2) ∫ cot (𝔵/2)`, `𝔳 = 𝔳_{t₀} - ∫ cot (𝔵/2)`, `𝔲 = 𝔲_{t₀} + γ B_s - (r/2) ∫ cot (𝔵/2)`,
and on the circle
`U = U_{t₀} exp (iγ B_s - (r/2) ∫ 𝒫(V/U))`, `V = V_{t₀} exp (-∫ 𝒫(V/U))`.
The last line is the integrated form of `dU/U = iγ dB - (k + r 𝒫(V/U)) dt/2`, `dV/V = -𝒫(V/U) dt`: the term `-k dt/2`
is the Itô correction of `exp (iγ B)`. -/
theorem reversed_driver {k w : ℝ} (hk : 0 < k) (hw : 0 < w) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PlaneRay} (ha : Measurable a) (hP : P.map a = wpLaw k (w - 2) 0) :
    (∀ᵐ ω ∂P, Continuous (tipAngle (a ω)) ∧ Continuous (gapAngle (a ω)) ∧ (∀ t, gapAngle (a ω) t ∈ Icc 0 (2 * π)) ∧
      (∀ t, cis (tipAngle (a ω) t) = Anc7.rayTip (a ω) t ∧ cis (forceAngle (a ω) t) = Anc7.rayForce (a ω) t) ∧
      ∀ s t, IntervalIntegrable (fun u => Real.cot (gapAngle (a ω) u / 2)) volume s t) ∧
    ∀ t₀ : ℝ, ∃ B : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (B · ω)) ∧ (∀ ω, B 0 ω = 0) ∧
      InteractingSLE.IsFilteredBrownianReal (InteractingSLE.Ito.nullAugmented (drivenFrom ha t₀) P) B P ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        gapAngle (a ω) (t₀ + s) = gapAngle (a ω) t₀ - √k * B s ω +
          w / 2 * ∫ u in t₀..t₀ + s, Real.cot (gapAngle (a ω) u / 2) ∧
        forceAngle (a ω) (t₀ + s) = forceAngle (a ω) t₀ - ∫ u in t₀..t₀ + s, Real.cot (gapAngle (a ω) u / 2) ∧
        tipAngle (a ω) (t₀ + s) = tipAngle (a ω) t₀ + √k * B s ω -
          (w + 2) / 2 * ∫ u in t₀..t₀ + s, Real.cot (gapAngle (a ω) u / 2) ∧
        Anc7.rayTip (a ω) (t₀ + s) = Anc7.rayTip (a ω) t₀ * Complex.exp (Complex.I * (√k * B s ω : ℝ) -
          ((w + 2) / 2 : ℝ) * ∫ u in t₀..t₀ + s, radQ (Anc7.rayForce (a ω) u / Anc7.rayTip (a ω) u)) ∧
        Anc7.rayForce (a ω) (t₀ + s) = Anc7.rayForce (a ω) t₀ *
          Complex.exp (-∫ u in t₀..t₀ + s, radQ (Anc7.rayForce (a ω) u / Anc7.rayTip (a ω) u)) := by
  have hgood : ∀ᵐ ω ∂P, Good (a ω) := ae_of_ae_map ha.aemeasurable (hP.symm ▸ ae_good hk hw)
  refine ⟨?_, fun t₀ => ?_⟩
  · filter_upwards [hgood] with ω h
    refine ⟨(h.contU.comp continuous_neg).neg, continuous_const.sub (h.contX.comp continuous_neg), fun t => ?_,
      fun t => ⟨cis_tip _ t, cis_force _ t⟩, fun s t => ?_⟩
    · have hm := h.mem (-t)
      exact ⟨by unfold gapAngle; linarith [hm.2], by unfold gapAngle; linarith [hm.1]⟩
    · simp only [cot_gap]; exact (h.intR s t).neg
  -- the noise, set to zero on a null set
  let G := (toMeasurable P {ω | ¬ Good (a ω)})ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGc : P Gᶜ = 0 := by simp only [G, compl_compl, measure_toMeasurable]; exact ae_iff.1 hgood
  have hGg : ∀ ω ∈ G, Good (a ω) := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  obtain ⟨hB, hBc⟩ := InteractingSLE.Ito.isFilteredBrownianReal_modify (filtered_comp hk hw t₀ ha hP) hG hGc
    fun ω hω => continuous_noise_startAt (hGg ω hω).contR (hGg ω hω).intR k w t₀
  refine ⟨_, hBc, fun ω => ?_, hB, ?_⟩
  · simp [rawB]
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hGc
  filter_upwards [hGa] with ω hω s
  have h := hGg ω hω
  simp only [hω, ite_true]
  obtain ⟨e1, e2⟩ := angles_eq (w := w) hk h t₀ s
  have e3 : tipAngle (a ω) (t₀ + s) = tipAngle (a ω) t₀ + √k * rawB k w t₀ s (a ω) -
      (w + 2) / 2 * ∫ u in t₀..t₀ + s, Real.cot (gapAngle (a ω) u / 2) := by
    unfold forceAngle at e2; linarith
  have e4 : ∫ u in t₀..t₀ + s, radQ (Anc7.rayForce (a ω) u / Anc7.rayTip (a ω) u) =
      Complex.I * ((∫ u in t₀..t₀ + s, Real.cot (gapAngle (a ω) u / 2) : ℝ) : ℂ) := by
    simp only [radQ_ratio h]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  refine ⟨e1, e2, e3, ?_, ?_⟩
  · rw [e4, ← cis_tip, ← cis_tip, e3]
    unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [e4, ← cis_force, ← cis_force, e2]
    unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

end MoT.S07G
