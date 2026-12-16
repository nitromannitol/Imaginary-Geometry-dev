import IGBlueprint.RadialMarkov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.GapContraction

open IGBlueprint

/-! Node 20.0, first conjunct (`GapContraction`): for common noise the difference of two gap
solutions is absolutely continuous, and differentiating its square with `(cot(x/2))' ≤ -1/2`
gives `|X_t - Y_t| ≤ e^{-a(t-s)/2} |X_s - Y_s|`, `a = (ρ+2)/2` (IG.tex, proof of 20.0,
"For common noise the difference is absolutely continuous ..."). -/

/-! ### The cotangent -/

theorem measurable_cot' : Measurable Real.cot := by
  have : Real.cot = fun x => Real.cos x / Real.sin x := funext Real.cot_eq_cos_div_sin
  rw [this]
  exact Real.measurable_cos.div Real.measurable_sin

theorem mul_cos_le_sin {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π) : y * Real.cos y ≤ Real.sin y := by
  rcases lt_or_ge y (π / 2) with hy | hy
  · have ht := Real.le_tan h0 hy
    have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy⟩
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact ht
  · have hc : Real.cos y ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hy (by linarith)
    have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
    nlinarith

theorem cot_le_inv {y : ℝ} (h0 : 0 < y) (h1 : y < π) : Real.cot y ≤ 1 / y := by
  have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hs h0, one_mul, mul_comm]
  exact mul_cos_le_sin h0.le h1.le

theorem neg_cot_le_inv {y : ℝ} (h0 : 0 < y) (h1 : y < π) : -Real.cot y ≤ 1 / (π - y) := by
  have e : -Real.cot y = Real.cot (π - y) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      neg_div]
  rw [e]
  exact cot_le_inv (by linarith) (by linarith)

/-- `|cot(v/2)| ≤ 2/v + 2/(2π - v)` on `(0, 2π)`. -/
theorem abs_cot_half_le {v : ℝ} (h0 : 0 < v) (h1 : v < 2 * π) :
    |Real.cot (v / 2)| ≤ 2 * v⁻¹ + 2 * (2 * π - v)⁻¹ := by
  have ha := cot_le_inv (y := v / 2) (by linarith) (by linarith)
  have hb := neg_cot_le_inv (y := v / 2) (by linarith) (by linarith)
  have e1 : 1 / (v / 2) = 2 * v⁻¹ := by field_simp
  have e2 : 1 / (π - v / 2) = 2 * (2 * π - v)⁻¹ := by
    have : (2 * π - v) ≠ 0 := by linarith
    field_simp
  rw [e1] at ha
  rw [e2] at hb
  have p1 : 0 < 2 * v⁻¹ := by positivity
  have p2 : 0 < 2 * (2 * π - v)⁻¹ := by
    have : 0 < 2 * π - v := by linarith
    positivity
  rw [abs_le]
  constructor <;> linarith

/-- The derivative of `cot(v/2)`. -/
theorem hasDerivAt_cot_half {v : ℝ} (hs : Real.sin (v / 2) ≠ 0) :
    HasDerivAt (fun v => Real.cot (v / 2)) (-(1 / (2 * Real.sin (v / 2) ^ 2))) v := by
  have e : (fun v => Real.cot (v / 2)) = fun v => Real.cos (v / 2) / Real.sin (v / 2) :=
    funext fun v => Real.cot_eq_cos_div_sin _
  rw [e]
  have h2 : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) v := (hasDerivAt_id v).div_const 2
  have hc := (Real.hasDerivAt_cos (v / 2)).comp v h2
  have hsn := (Real.hasDerivAt_sin (v / 2)).comp v h2
  refine (hc.div hsn hs).congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq (v / 2)
  simp only [Function.comp_apply]
  field_simp
  linear_combination (-1 : ℝ) * hsc

/-- `cot(v/2) + v/2` is antitone on `(0, 2π)`. -/
theorem antitoneOn_cot_half : AntitoneOn (fun v => Real.cot (v / 2) + v / 2) (Ioo 0 (2 * π)) := by
  have hs : ∀ v ∈ Ioo (0 : ℝ) (2 * π), Real.sin (v / 2) ≠ 0 := fun v hv =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1]) (by linarith [hv.2])).ne'
  have hd : ∀ v ∈ Ioo (0 : ℝ) (2 * π), HasDerivAt (fun v => Real.cot (v / 2) + v / 2)
      (-(1 / (2 * Real.sin (v / 2) ^ 2)) + 1 / 2) v := fun v hv =>
    (hasDerivAt_cot_half (hs v hv)).add ((hasDerivAt_id v).div_const 2)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
  · exact fun v hv => (hd v hv).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun v hv => (hd v hv).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro v hv
    rw [(hd v hv).deriv]
    have h1 : 0 < Real.sin (v / 2) := by
      rcases (hs v hv).lt_or_gt with h | h
      · exact absurd h (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.1])
          (by linarith [hv.2])))
      · exact h
    have h2 : Real.sin (v / 2) ^ 2 ≤ 1 := by
      rw [sq]; nlinarith [Real.sin_le_one (v / 2)]
    have h3 : 0 < Real.sin (v / 2) ^ 2 := by positivity
    have : 1 / 2 ≤ 1 / (2 * Real.sin (v / 2) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith

/-- The one-sided Lipschitz bound `(x-y)(cot(x/2) - cot(y/2)) ≤ -(x-y)²/2` on `(0, 2π)`. -/
theorem cot_half_monotone {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Ioo 0 (2 * π)) :
    (x - y) * (Real.cot (x / 2) - Real.cot (y / 2)) ≤ -((x - y) ^ 2) / 2 := by
  rcases le_total x y with h | h
  · have := antitoneOn_cot_half hx hy h
    simp only at this
    nlinarith
  · have := antitoneOn_cot_half hy hx h
    simp only at this
    nlinarith

/-! ### Integrability of the drift -/

theorem intervalIntegrable_cot {X : Angle} {t : ℝ≥0} (hX : Continuous X)
    (h : noCollisionTime X t) :
    IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal / 2)) volume 0 t := by
  obtain ⟨hae, h1, h2⟩ := h
  have hg : IntervalIntegrable (fun u : ℝ => 2 * (X u.toNNReal)⁻¹ + 2 * (2 * π - X u.toNNReal)⁻¹)
      volume 0 t := (h1.const_mul 2).add (h2.const_mul 2)
  have hxc : Continuous fun u : ℝ => X u.toNNReal := hX.comp continuous_real_toNNReal
  refine hg.mono_fun ?_ ?_
  · exact (measurable_cot'.comp (hxc.measurable.div_const 2)).aestronglyMeasurable
  · have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 t := by
      rw [uIoc_of_le (NNReal.coe_nonneg t)]; exact Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with u hu
    have hp1 : 0 < 2 * (X u.toNNReal)⁻¹ := by have := hu.1; positivity
    have hp2 : 0 < 2 * (2 * π - X u.toNNReal)⁻¹ := by
      have : 0 < 2 * π - X u.toNNReal := by linarith [hu.2]
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (add_pos hp1 hp2)]
    exact abs_cot_half_le hu.1 hu.2

/-! ### The contraction -/

theorem gapContraction (q ρ μ : ℝ) (hr : -2 ≤ ρ) : GapContraction q ρ μ := by
  intro B X Y hX hY s t hst
  set a := (ρ + 2) / 2 with ha_def
  have ha : 0 ≤ a := by rw [ha_def]; linarith
  set T : ℝ := (t : ℝ) with hT_def
  set S : ℝ := (s : ℝ) with hS_def
  have hST : S ≤ T := hst
  have hS0 : 0 ≤ S := s.2
  let fX : ℝ → ℝ := fun u => Real.cot (X u.toNNReal / 2)
  let fY : ℝ → ℝ := fun u => Real.cot (Y u.toNNReal / 2)
  have hIX : IntervalIntegrable fX volume 0 T := intervalIntegrable_cot hX.1 ((hX.2.2 t).2.1)
  have hIY : IntervalIntegrable fY volume 0 T := intervalIntegrable_cot hY.1 ((hY.2.2 t).2.1)
  let D : ℝ → ℝ := fun u => (X 0 - Y 0) + a * ((∫ v in (0 : ℝ)..u, fX v) - ∫ v in (0 : ℝ)..u, fY v)
  have hD : ∀ τ : ℝ≥0, D τ = X τ - Y τ := by
    intro τ
    have e1 := (hX.2.2 τ).2.2
    have e2 := (hY.2.2 τ).2.2
    simp only [D, fX, fY]
    unfold cotInt at e1 e2
    rw [e1, e2]
    ring
  let E : ℝ → ℝ := fun u => Real.exp (a * u) * (D u * D u)
  -- absolute continuity
  have h0T : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hsub : uIcc S T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hST, uIcc_of_le (hS0.trans hST)]
    exact Icc_subset_Icc hS0 le_rfl
  have hAX := (hIX.absolutelyContinuousOnInterval_intervalIntegral h0T).mono hsub
  have hAY := (hIY.absolutelyContinuousOnInterval_intervalIntegral h0T).mono hsub
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => X 0 - Y 0) S T :=
    (LipschitzWith.const (X 0 - Y 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hAD : AbsolutelyContinuousOnInterval D S T :=
    hconst.add ((hAX.sub hAY).const_mul a)
  have hexp : AbsolutelyContinuousOnInterval (fun u => Real.exp (a * u)) S T :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn)
  have hAE : AbsolutelyContinuousOnInterval E S T := hexp.mul (hAD.mul hAD)
  have hFTC := hAE.integral_deriv_eq_sub
  -- the derivative is nonpositive almost everywhere
  have hcolX := (hX.2.2 t).2.1.1
  have hcolY := (hY.2.2 t).2.1.1
  rw [ae_restrict_iff' measurableSet_Icc] at hcolX hcolY
  have hderX := hIX.ae_hasDerivAt_integral
  have hderY := hIY.ae_hasDerivAt_integral
  have hneg : ∀ᵐ u ∂volume.restrict (Icc S T), deriv E u ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcolX, hcolY, hderX, hderY] with u hux huy hdx hdy hu
    have hu0 : u ∈ Icc 0 T := ⟨hS0.trans hu.1, hu.2⟩
    have hu0' : u ∈ uIcc 0 T := by rw [uIcc_of_le (hS0.trans hST)]; exact hu0
    have hDX := hdx hu0' 0 h0T
    have hDY := hdy hu0' 0 h0T
    have hDD : HasDerivAt D (a * (fX u - fY u)) u := by
      have := ((hDX.sub hDY).const_mul a).const_add (X 0 - Y 0)
      exact this
    have hexpd : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * u) * a) u := by
      have := ((hasDerivAt_id u).const_mul a).exp
      simpa [mul_comm] using this
    have hEd := hexpd.mul (hDD.mul hDD)
    rw [show deriv E u = _ from hEd.deriv]
    have hDu : D u = X u.toNNReal - Y u.toNNReal := by
      have := hD u.toNNReal
      rwa [Real.coe_toNNReal _ hu0.1] at this
    have key := cot_half_monotone (hux hu0) (huy hu0)
    simp only [Pi.mul_apply, fX, fY]
    rw [hDu]
    set d := X u.toNNReal - Y u.toNNReal
    set c := Real.cot (X u.toNNReal / 2) - Real.cot (Y u.toNNReal / 2)
    have hE0 : 0 < Real.exp (a * u) := Real.exp_pos _
    have hea : 0 ≤ Real.exp (a * u) * a := mul_nonneg hE0.le ha
    have hk : 0 ≤ -(d * d + 2 * (d * c)) := by nlinarith
    nlinarith [mul_nonneg hea hk]
  have hint : ∫ u in S..T, deriv E u ≤ 0 := by
    have := intervalIntegral.integral_nonneg_of_ae_restrict hST
      (f := fun u => -deriv E u) (by filter_upwards [hneg] with u hu; simp only [Pi.zero_apply]; linarith)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hE : E T ≤ E S := by linarith
  -- conclude
  have hDT := hD t
  have hDS := hD s
  simp only [E] at hE
  rw [hDT, hDS] at hE
  set dT := X t - Y t
  set dS := X s - Y s
  have hkey : dT ^ 2 ≤ (Real.exp (-((ρ + 2) / 4) * (T - S)) * |dS|) ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    have he : ((2 : ℕ) : ℝ) * (-((ρ + 2) / 4) * (T - S)) = a * S - a * T := by
      rw [ha_def]; push_cast; ring
    rw [he, Real.exp_sub]
    have hT0 : 0 < Real.exp (a * T) := Real.exp_pos _
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
    nlinarith
  exact abs_le_of_sq_le_sq hkey (by positivity)

end IGBlueprint.Lib.GapContraction
