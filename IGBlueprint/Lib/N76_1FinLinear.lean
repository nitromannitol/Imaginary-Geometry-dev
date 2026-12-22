import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinSmear
import IGBlueprint.Lib.N76_1FinChart

/-!
# Node 76.1, step 3: small image circles are read like round circles

`step_linear`: on compact sets, the reading of the image of the circle of radius `r` around `z` differs from
the reading of the round circle of radius `r ‖F' z‖` around `F z` by a quantity which tends to `0` with `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1CircleIndex N76_1ZeroWidth N76_1ChartGeometry

/-- The circle law is invariant under rotation. -/
theorem circle_rot {e : ℂ} (he : ‖e‖ = 1) :
    (circleUnif 0 1).map (fun v => e * v) = circleUnif 0 1 := by
  have hm : Measurable fun v : ℂ => e * v := by fun_prop
  have hp : IsProbabilityMeasure ((circleUnif 0 1).map fun v : ℂ => e * v) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff e).1 he
  refine Measure.ext fun E hE => ?_
  rw [← measureReal_eq_measureReal_iff]
  have h1 : ∀ μ : Measure ℂ, μ.real E = ∫ v, E.indicator 1 v ∂μ := fun μ =>
    (integral_indicator_one hE).symm
  have hi : Measurable (E.indicator (1 : ℂ → ℝ)) := measurable_one.indicator hE
  rw [h1, h1, integral_map hm.aemeasurable hi.aestronglyMeasurable,
    CoordReg.integral_circleUnif_eq_circleAverage
      (g := fun v => E.indicator 1 (Complex.exp (θ * Complex.I) * v)) (hi.comp hm),
    CoordReg.integral_circleUnif_eq_circleAverage hi, Real.circleAverage_eq_integral_add (f := E.indicator 1) θ,
    Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  congr 1
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem rawRead_congr {U : Window} (h : Fld U) {c c' : CurveIndex}
    (hc : (circleUnif 0 1).map (circleEval (c, 0)) = (circleUnif 0 1).map (circleEval (c', 0))) :
    rawRead h c = rawRead h c' := by
  have h1 : ∀ s, smoothRead h c s = smoothRead h c' s := fun s => by
    unfold smoothRead
    rw [show circleEval (c, s) = circleEval (c, 0) from rfl,
      show circleEval (c', s) = circleEval (c', 0) from rfl, hc]
  unfold rawRead
  simp_rw [h1]

/-- The affine part of a chart at a point. -/
def aff (F : ℂ → ℂ) (z w : ℂ) : ℂ := F z + deriv F z * (w - z)

theorem aff_diff (F : ℂ → ℂ) (z : ℂ) : DifferentiableOn ℂ (aff F z) (points (⊤ : Window)) := by
  unfold aff
  fun_prop

theorem curve_law {L : ℂ → ℂ} (hL : Continuous L) (z : ℂ) (r : ℝ) :
    (circleUnif 0 1).map (circleEval (curve L z r, 0)) = (circleUnif 0 1).map fun v => L (z + r • v) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_unit_circle] with v hv
  let u : UnitCircle := ⟨v, by simpa [mem_sphere, dist_zero_right] using hv⟩
  change circleEval (curve L z r, 0) u.val = _
  have h : Continuous fun u : UnitCircle => L (z + r • u.val) := by fun_prop
  rw [circleEval_coe]
  unfold curve
  rw [dite_eq_left h]
  rfl

theorem rawRead_aff {U : Window} (h : Fld U) (F : ℂ → ℂ) (z : ℂ) (r : ℝ) :
    rawRead h (curve (aff F z) z r) = rawRead h (curve id (F z) (r * ‖deriv F z‖)) := by
  refine rawRead_congr h ?_
  rw [curve_law (by unfold aff; fun_prop), curve_law continuous_id]
  obtain ⟨e, he, hd⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ deriv F z = ‖deriv F z‖ * e := by
    by_cases h0 : deriv F z = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · have hn : (‖deriv F z‖ : ℂ) ≠ 0 := by simpa using h0
      exact ⟨deriv F z / ‖deriv F z‖, by simp [h0], by field_simp⟩
  conv_rhs => rw [← circle_rot he, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext v
  simp only [Function.comp, aff, id, add_sub_cancel_left, Complex.real_smul]
  nth_rewrite 1 [hd]
  push_cast
  ring

theorem buffer_move {U : Window} {B k : ℕ} {y y' : ℂ} (hy : y ∈ buffer U ((B : ℝ) + 1) (aa k))
    (hd : ‖y' - y‖ ≤ aa k) : y' ∈ buffer U (((B + 1 : ℕ) : ℝ) + 1) (aa (2 * k + 1)) := by
  have h2 : 2 * aa (2 * k + 1) = aa k := by
    unfold aa
    push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hy1 : ‖y‖ ≤ (B : ℝ) + 1 := mem_closedBall_zero_iff.1 hy.1
  refine ⟨mem_closedBall_zero_iff.2 ?_, mem_iInter.2 fun w => ?_⟩
  · have := norm_add_le (y' - y) y
    rw [sub_add_cancel] at this
    push_cast
    linarith [aa_le_one k]
  · have h3 : 2 * aa k ≤ dist y w.val := mem_iInter.1 hy.2 w
    have h4 := dist_triangle y y' w.val
    rw [dist_comm y y', dist_eq_norm y' y] at h4
    show 2 * aa (2 * k + 1) ≤ dist y' w.val
    rw [h2]
    linarith

/-- The comparison near one point. -/
theorem linear_local {U V : Window} {F : ℂ → ℂ} {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {z₀ : ℂ} (hz₀ : z₀ ∈ points V) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedBall z₀ ρ, ∀ r ∈ Ioo 0 δ,
      |rawRead h (curve F z r) - rawRead h (curve id (F z) (r * ‖deriv F z‖))| ≤ ε := by
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (V.isOpen.mem_nhds hz₀)
  obtain ⟨B, k, m, hR⟩ := exists_room hF hi hm hρ
  have hK := isCompact_closedBall z₀ ρ
  obtain ⟨C, hC0, hC⟩ := circle_quadratic V.isOpen hK (convex_closedBall z₀ ρ) hρ hF
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((hF.deriv V.isOpen).continuousOn.mono hρ)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD z₀ (mem_closedBall_self hρ0.le))
  have hm0 := hR.pos
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, mm l < m / 4 ∧ C ≤ l :=
    ((mm_tendsto.eventually (Iio_mem_nhds (by linarith : 0 < m / 4))).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)).exists
  obtain ⟨M, hM0, hM⟩ := class_control hh 0 (B + 1) (2 * k + 1) l
  have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one qq_pos.le qq_lt_one).const_mul M
  rw [mul_zero] at hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.eventually (Iio_mem_nhds hε))
  have hR' : Room U F z₀ ρ (B + 1) (2 * k + 1) (m / 2) :=
    ⟨fun w hw => (hR.bound w hw).trans (by push_cast; linarith),
      fun w hw => buffer_move (hR.buf w hw) (by rw [sub_self, norm_zero]; exact (aa_pos k).le),
      by linarith, fun w hw w' hw' => le_trans (mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _)) (hR.low w hw w' hw')⟩
  have e1 : ∀ᶠ r : ℝ in 𝓝 0, 2 * r < ρ / 2 := by
    have hc : Continuous fun r : ℝ => 2 * r := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using half_pos hρ0))
  have e2 : ∀ᶠ r : ℝ in 𝓝 0, C * r < m / 2 := by
    have hc : Continuous fun r : ℝ => C * r := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using half_pos hm0))
  have e3 : ∀ᶠ r : ℝ in 𝓝 0, D * (2 * r) < aa k := by
    have hc : Continuous fun r : ℝ => D * (2 * r) := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using aa_pos k))
  have e4 : ∀ᶠ r : ℝ in 𝓝 0, r < (1 / 2 : ℝ) ^ (N + 1) := Iio_mem_nhds (by positivity)
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨ρ / 2, half_pos hρ0, δ, hδ, fun z hz r hr => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hsub (show dist r 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2)
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := g4.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hz1 : ‖z - z₀‖ ≤ ρ / 2 := by rw [← dist_eq_norm]; exact hz
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr0 hr1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hnN : N ≤ n := by
    by_contra hlt
    have : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hr2 : rr 0 = 2 := by unfold rr; norm_num
  have hb2 : closedBall z (r * rr 0) ⊆ closedBall z₀ ρ := ball_in (by rw [hr2]; linarith)
  have hb1 : closedBall z r ⊆ closedBall z₀ ρ := ball_in (by linarith)
  have hzm : z ∈ closedBall z₀ ρ := hb1 (mem_closedBall_self hr0.le)
  have hw : mm l * (1 / 2 : ℝ) ^ n ≤ m / 2 * r := by
    rw [pow_succ] at hn1
    have h1 : (1 / 2 : ℝ) ^ n ≤ 2 * r := by linarith
    have h2 := mul_le_mul hl1.le h1 (by positivity) (by linarith)
    linarith
  have hc1 := curve_good hF hρ hR' (μ := mm l) (n := n) hr0 (one_lt_rr 0).le hb2 hw (aa_pos _) le_rfl
  -- the derivative is bounded below
  have hder : m / 2 ≤ ‖deriv F z‖ := by
    have h1 := hC z r hr0.le hb1 1 (by simp)
    have h2 := hR.low _ (hb1 (show z + r • (1 : ℂ) ∈ closedBall z r by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_pos hr0])) z hzm
    rw [add_sub_cancel_left, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hr0] at h2
    have h3 := norm_sub_norm_le (F (z + r • (1 : ℂ)) - F z) (deriv F z * (r • (1 : ℂ)))
    rw [norm_mul, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hr0, sub_sub] at h3
    have h4 : m * r - ‖deriv F z‖ * r ≤ C * r * r := by nlinarith
    have h5 : C * r * r ≤ m / 2 * r := mul_le_mul_of_nonneg_right g2.le hr0.le
    by_contra hlt
    have := mul_lt_mul_of_pos_right (not_le.1 hlt) hr0
    linarith
  have hmove : ∀ w ∈ closedBall z (2 * r), ‖aff F z w - F z‖ ≤ aa k := fun w hw => by
    unfold aff
    rw [add_sub_cancel_left, norm_mul]
    have h1 : ‖w - z‖ ≤ 2 * r := by rw [← dist_eq_norm]; exact hw
    exact (mul_le_mul (hD z hzm) h1 (norm_nonneg _) hD0).trans g3.le
  have hbuf : ∀ w ∈ closedBall z (2 * r),
      aff F z w ∈ buffer U (((B + 1 : ℕ) : ℝ) + 1) (aa (2 * k + 1)) := fun w hw =>
    buffer_move (hR.buf z hzm) (hmove w hw)
  have hR2 : Room U (aff F z) z (2 * r) (B + 1) (2 * k + 1) (m / 2) :=
    ⟨fun w hw => mem_closedBall_zero_iff.1 (hbuf w hw).1, hbuf, by linarith, fun w _ w' _ => by
      have h1 : aff F z w - aff F z w' = deriv F z * (w - w') := by unfold aff; ring
      rw [h1, norm_mul]
      exact mul_le_mul_of_nonneg_right hder (norm_nonneg _)⟩
  have hc2 := curve_good (V := ⊤) (aff_diff F z) (fun _ _ => mem_univ _) hR2 (μ := mm l) (n := n) hr0
    (one_lt_rr 0).le (by rw [hr2, mul_comm]) hw (aa_pos _) le_rfl
  rw [← rawRead_aff h F z r, ← Real.dist_eq]
  refine ((hM n).2.1 _ hc1 _ hc2 ?_).trans (hN n hnN).le
  have h1 : dist (curve F z r) (curve (aff F z) z r) ≤ C * r ^ 2 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun u => ?_
    rw [curve_apply hF hr0.le (hb1.trans hρ), curve_apply (V := ⊤) (aff_diff F z) hr0.le
      (fun _ _ => mem_univ _), dist_eq_norm]
    have := hC z r hr0.le hb1 u.val (by simp)
    unfold aff
    rwa [add_sub_cancel_left]
  refine h1.trans ?_
  have h2 : r ^ 2 ≤ (1 / 2 : ℝ) ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]
    exact pow_le_pow_left₀ hr0.le hn2 2
  exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)

/-- **Step 3.** -/
theorem step_linear : StepLinear := by
  intro U V F h hh hF hi hm K hKV hK ε hε
  refine hK.induction_on (p := fun S => ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ r ∈ Ioo 0 δ,
    |rawRead h (curve F z r) - rawRead h (curve id (F z) (r * ‖deriv F z‖))| ≤ ε)
    ⟨1, one_pos, fun z hz => hz.elim⟩ (fun S T hST ⟨δ, hδ, hd⟩ => ⟨δ, hδ, fun z hz => hd z (hST hz)⟩)
    (fun S T ⟨δ, hδ, hd⟩ ⟨δ', hδ', hd'⟩ => ⟨min δ δ', lt_min hδ hδ', fun z hz r hr => ?_⟩)
    fun z hz => ?_
  · rcases hz with hz | hz
    · exact hd z hz r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    · exact hd' z hz r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  · obtain ⟨ρ, hρ, h1⟩ := linear_local hh hF hi hm (hKV hz) hε
    exact ⟨closedBall z ρ, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hρ), h1⟩

end IGBlueprint.Lib.N76_1Fin
